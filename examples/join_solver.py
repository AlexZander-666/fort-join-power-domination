"""Exact join interface for two arbitrary nonempty disjoint simple graph factors.

factor() may use exponential work. combine() sees only names and the two
polynomial-size factor tables. Input graphs never enter the combiner.
"""
from pathlib import Path
from typing import NamedTuple
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from solver import Table, bounded, product_table


class Factor(NamedTuple):
    labels: tuple
    table: Table


def factor(graph):
    """Enumerate actual subsets within this factor only."""
    if not isinstance(graph,dict) or set(graph)!={'vertices','edges'}:
        raise ValueError("expected vertices and edges")
    names,edges=graph['vertices'],graph['edges']
    if (not isinstance(names,list) or not names or not isinstance(edges,list) or
        not all(isinstance(v,str) and v for v in names) or len(set(names))!=len(names)):
        raise ValueError("expected distinct vertex names in a nonempty factor")
    n=len(names)
    index={v:i for i,v in enumerate(names)}
    matrix=[0]*n
    for e in edges:
        if (not isinstance(e,list) or len(e)!=2 or
            not all(isinstance(v,str) and v in index for v in e) or e[0]==e[1]):
            raise ValueError("invalid edge")
        i,j=(index[v] for v in e)
        if matrix[i] & (1<<j):
            raise ValueError("duplicate undirected edge")
        matrix[i] |= 1<<j
        matrix[j] |= 1<<i
    forts=[]
    for f in range(1,1<<n):
        hood=f
        for i,adj in enumerate(matrix):
            if f & (1<<i):
                continue
            level=(adj&f).bit_count()
            if level==1:
                break
            if level>1:
                hood |= 1<<i
        else:
            forts.append((min(2,f.bit_count()),hood))
    table=Table(n)
    for d in range(1<<n):
        row=[d.bit_count(),None,None]
        for c,hood in forts:
            fee=(d&hood).bit_count()
            if row[c] is None or fee<row[c]:
                row[c]=fee
        table.add(tuple(row),d)
    return Factor(tuple(names),table)


def extract(factor,i):
    placement=factor.table.slots[i][1]
    return [v for j,v in enumerate(factor.labels) if placement & (1<<j)]


def combine(left,right,bits):
    if set(left.labels)&set(right.labels):
        raise ValueError("factors must have disjoint names")
    n=left.table.n+right.table.n
    k=bounded(bits,n)
    if k>=n:
        return None
    parent=product_table(left.table,right.table,True)
    best=min(((d,i) for i,(d,_,fee) in parent.rows() if fee>k),default=None)
    if best is None:
        return None
    d,i=best
    a,b=parent.slots[i][1]
    chosen=extract(left,a)+extract(right,b)
    if len(chosen)!=d:
        raise ArithmeticError("wrong cardinality")
    return {'size':d,'vertices':chosen}


def solve(instance):
    if not isinstance(instance,dict) or set(instance)!={'k','left','right'}:
        raise ValueError("expected k, left and right")
    return combine(factor(instance['left']),factor(instance['right']),instance['k'])


if __name__=='__main__':
    try:
        print(json.dumps(solve(json.load(sys.stdin)),ensure_ascii=False))
    except (ValueError,TypeError) as e:
        print(str(e),file=sys.stderr)
        sys.exit(2)
