"""Exact reference implementation for a promised, labeled decomposition in postfix order.

Usage: python3 -IB solver.py < instance.json
No graph recognition or enumeration of failures. A null result means infeasible.
The public interface is solve(instance). The kernel also exposes all root rows
and a labeled witness for each one. Uses only the Python standard library.
"""
import json
import sys
from pathlib import Path
from typing import NamedTuple
sys.path.insert(0,str(Path(__file__).resolve().parent))
from profiles import rows, merge, charge, head, mask, universal


class Node(NamedTuple):
    op: str
    n: int
    labels: tuple
    kids: tuple


def plan(commands):
    """Validate the promised syntax before applying even the global k>=n guard."""
    if not isinstance(commands, list):
        raise ValueError("tree must be a postfix list")
    nodes, roots, used = [], [], set()
    for command in commands:
        if not isinstance(command,list) or not command:
            raise ValueError("each node must be a nonempty list")
        op, *args = command
        if op == 'v' and len(args)==1:
            names, kids = tuple(args), ()
        elif op in ('union','join') and len(args)==0 and len(roots)>=2:
            right, left = roots.pop(), roots.pop()
            names, kids = (), (left,right)
        elif op in ('thin','thick') and len(args)==3:
            feet, clique, has_head = args
            if (not isinstance(feet,list) or not isinstance(clique,list) or
                len(feet)!=len(clique) or len(feet)<2 or
                not isinstance(has_head,bool) or (has_head and not roots)):
                raise ValueError("spider needs two equally long lists of length >=2 and an available optional head")
            names = tuple(feet+clique)
            kids = (roots.pop(),) if has_head else ()
        else:
            raise ValueError("unknown operation, wrong arity, or missing operands")
        for name in names:
            if not isinstance(name,str) or not name or name in used:
                raise ValueError("vertex labels must be distinct, nonempty strings")
            used.add(name)
        n = len(names)+sum(nodes[j].n for j in kids)
        roots.append(len(nodes))
        nodes.append(Node(op,n,names,kids))
    if len(roots)!=1:
        raise ValueError("expected one nonempty root")
    return nodes


def bounded(bits,n):
    if not isinstance(bits,str) or not bits:
        raise ValueError("k must be a nonempty binary string")
    value=0
    for b in bits:
        if b not in '01':
            raise ValueError("invalid binary digit")
        if value<n:
            value=min(n, 2*value+int(b)) if value else int(b)
    return value


def code(v):
    return 0 if v is None else v+1


def location(n,key):
    d,a,b=key
    if not (0<=d<=n and (a is None or 0<=a<=min(d,1)) and (b is None or 0<=b<=d)):
        raise ArithmeticError("out-of-range row")
    return (3*d+code(a))*(n+2)+code(b)


class Table:
    def __init__(self,n):
        self.n=n
        self.slots=[None]*(3*(n+1)*(n+2))
        self.active=[]

    def add(self,key,pointer):
        i=location(self.n,key)
        row=self.slots[i]
        if row is None:
            self.slots[i]=(key,pointer)
            self.active.append(i)
        elif row[0]!=key:
            raise ArithmeticError("slot collision")

    def rows(self):
        for i in self.active:
            yield i,self.slots[i][0]


def product_table(left,right,joined):
    """No access to either factor graph is used."""
    out=Table(left.n+right.n)
    for i,a in left.rows():
        for j,b in right.rows():
            out.add(merge(joined,a,b),(i,j))
    return out


def stream_spider(thick,counts,m,center,H):
    """One row-composition iterator per D-type, two minimum accumulators."""
    a,b,c,d=counts
    entry=[H[0]+b+c+2*d,None,None]
    for r0 in rows(a):
        for r1 in rows(b):
            for r2 in rows(c):
                for r3 in rows(d):
                    M=(r0,r1,r2,r3)
                    for z in range(3):
                        result=charge(thick,M,z)
                        if result is None:
                            continue
                        cls,y,fee=result
                        rest=head(y,z,m,center,H)
                        if rest is not None and (entry[cls] is None or fee+rest<entry[cls]):
                            entry[cls]=fee+rest
    return tuple(entry)


def make_spider(thick,t,H):
    """Adjacency masks in paired order, then head order."""
    K=mask(t)<<t
    HH=mask(len(H))<<(2*t)
    adj=[0]*(2*t)
    for i in range(t):
        other=K^(1<<(t+i))
        adj[i]=other if thick else 1<<(t+i)
        adj[t+i]=other|HH|(adj[i]>>t)
    return tuple(adj)+tuple((h<<(2*t))|K for h in H)


def binary_graph(A,B,joined):
    p=len(A)
    left=mask(p) if joined else 0
    right=mask(len(B))<<p if joined else 0
    return tuple(x|right for x in A)+tuple((x<<p)|left for x in B)


def build(nodes):
    """Postorder. Keep only child records, numeric pointers and adjacency for live roots."""
    empty=Table(0)
    empty.add((0,None,None),())
    tables,adj=[],[]
    for op,n,names,kids in nodes:
        if op=='v':
            T=Table(1)
            T.add((0,0,None),0)
            T.add((1,1,None),1)
            G=(0,)
        elif op in ('union','join'):
            l,r=kids
            T=product_table(tables[l],tables[r],op=='join')
            G=binary_graph(adj[l],adj[r],op=='join')
        else:
            t=len(names)//2
            m=n-2*t
            head_table=tables[kids[0]] if kids else empty
            graph=adj[kids[0]] if kids else ()
            center=universal(graph)
            T=Table(n)
            for counts in rows(t):
                for i,H in head_table.rows():
                    key=stream_spider(op=='thick',counts,m,center,H)
                    T.add(key,(i,counts))
            G=make_spider(op=='thick',t,graph)
        for j in kids:
            adj[j]=None
        tables.append(T)
        adj.append(G)
    return tables,adj[-1]


def backtrack(nodes,tables,slot):
    """Each selected record refers to one actual slot in each of its children."""
    out=[]
    work=[(len(nodes)-1,slot)]
    while work:
        at,i=work.pop()
        op,_,names,kids=nodes[at]
        _,ref=tables[at].slots[i]
        if op=='v':
            if ref:
                out.append(names[0])
        elif op in ('join','union'):
            work.append((kids[1],ref[1]))
            work.append((kids[0],ref[0]))
        else:
            h,counts=ref
            t=len(names)//2
            k=0
            for color,num in enumerate(counts):
                for _ in range(num):
                    if color&1:
                        out.append(names[k])
                    if color&2:
                        out.append(names[t+k])
                    k+=1
            if k!=t:
                raise ArithmeticError("wrong color mass")
            if kids:
                work.append((kids[0],h))
    return out


def optimum(nodes,tables,k):
    chosen=None
    for i,(d,a,b) in tables[-1].rows():
        if (a is None or a>k) and (b is None or b>k):
            if chosen is None or d<chosen[0]:
                chosen=d,i
    if chosen is None:
        return None
    d,i=chosen
    placement=backtrack(nodes,tables,i)
    if len(placement)!=d:
        raise ArithmeticError("size mismatch after reconstruction")
    return {'size':d, 'vertices':placement}


def solve(instance):
    if not isinstance(instance,dict) or set(instance)!={'k','tree'}:
        raise ValueError("expected exactly k and tree")
    nodes=plan(instance['tree'])
    n=nodes[-1].n
    k=bounded(instance['k'],n)
    if k==n:
        return None
    tables,_=build(nodes)
    return optimum(nodes,tables,k)


if __name__=='__main__':
    try:
        print(json.dumps(solve(json.load(sys.stdin)),ensure_ascii=False))
    except (ValueError,TypeError) as error:
        print(str(error),file=sys.stderr)
        sys.exit(2)
