"""Exact profile DP on promised decomposition trees. None denotes an absent class.
Vertices of a spider in order: feet, clique, head. No cap depending on k.
"""
from itertools import product

EMPTY=('empty',)
V=('v',)
def union(a,b): return ('u',a,b)
def join(a,b): return ('j',a,b)
def spider(thick,t,h=EMPTY): return ('s',thick,t,h)
def mask(n): return (1<<n)-1
def bit(d,i): return (d>>i)&1
def rows(t):
    """All weak compositions of t into the four types 00,10,01,11."""
    for a in range(t+1):
        for b in range(t-a+1):
            for c in range(t-a-b+1):
                yield a,b,c,t-a-b-c
def least(*a):return min((x for x in a if x is not None),default=None)
def plus(x,y):return None if x is None or y is None else x+y
def merge(joined,l,r):
    d,a,b=l; e,c,f=r
    if joined:
        return d+e,None,least(d+e,plus(b,e),plus(f,d))
    return d+e,least(a,c),least(b,f,plus(a,c))

def graph(T):
    if T==EMPTY: return ()
    if T==V: return (0,)
    if T[0] in ('u','j'):
        op,L,R=T; A=graph(L); B=graph(R); p=len(A); q=len(B)
        assert p and q
        return (tuple(x | ((mask(q)<<p) if op=='j' else 0) for x in A)+
                tuple((y<<p) | (mask(p) if op=='j' else 0) for y in B))
    op,thick,t,H=T; assert op=='s' and t>=2
    h=graph(H); K=mask(t)<<t
    A=[0]*(2*t)+[(x<<(2*t))|K for x in h]
    for i in range(t):
        A[i]=K^(1<<(t+i)) if thick else 1<<(t+i)
        A[t+i]=((K^(1<<(t+i))) | (mask(len(h))<<(2*t)) | (A[i]>>t))
    return tuple(A)

def universal(adj):
    return any(x.bit_count()==len(adj)-1 for x in adj)

def head(y,z,m,univ,H,wrong=False):
    """y: number of selected fort clique vertices, z: head class 0,1,2+.
    Return minimum head charge or None. wrong=True only for mutation testing.
    """
    d,a,b=H
    if y==0:return (0,a,b)[z]
    if y==1:
        if wrong: ok=(False,a is not None,b is not None)[z]
        else: ok=(m==0,univ,m>=2)[z]
    else: ok=m>=z
    return d if ok else None

def counts(t,D):
    c=[0]*4
    for i in range(t): c[bit(D,i)+2*bit(D,t+i)]+=1
    return tuple(c)
def install(c):
    """Deterministic representative, respecting pair correlation."""
    i=0; out=0; t=sum(c)
    for j,n in enumerate(c):
        block=mask(n)<<i
        if j&1: out |= block
        if j&2: out |= block<<t
        i+=n
    return out

def charge(thick,M,z):
    """M[i][j] counts D-type i and F-type j. Compute all nonhead tests."""
    x=sum(row[1]+row[3] for row in M)
    y=sum(row[2]+row[3] for row in M)
    if x+y+z==0: return None
    cost=0
    for i,row in enumerate(M):
        for j,num in enumerate(row):
            if not num:continue
            f=j&1; c=j>>1
            p=y-c if thick else c
            q=(y-c)+z+(x-f if thick else f)
            if (not f and p==1) or (not c and q==1):return None
            cost+=num*((i&1)*int(f or p>0)+(i>>1)*int(c or q>0))
    return min(2,x+y+z),y,cost

def spider_profile(thick,c,m,univ,H,wrong=False):
    out=[H[0]+c[1]+c[2]+2*c[3],None,None]
    # Only four rows. Iterator pools have O((t+1)^3) entries in total.
    for M in product(*(rows(n) for n in c)):
        for z in range(3):
            r=charge(thick,M,z)
            if r is None:continue
            b,y,p=r
            h=head(y,z,m,univ,H,wrong)
            if h is not None: out[b]=least(out[b],p+h)
    return tuple(out)

def table(T):
    """Return order and all attainable joint records with decision traces."""
    if T==EMPTY:return 0,{(0,None,None):('empty',)}
    if T==V:return 1,{(i,i,None):('v',i) for i in (0,1)}
    R={}
    if T[0] in ('u','j'):
        op,L,Q=T; p,A=table(L); q,B=table(Q)
        assert p and q
        for l,t1 in A.items():
            for r,t2 in B.items():
                key=merge(op=='j',l,r)
                R.setdefault(key,(op,p,t1,t2))
        return p+q,R
    op,thick,t,h=T; assert op=='s' and t>=2
    m,B=table(h); u=universal(graph(h))
    for c in rows(t):
        for H,tr in B.items():
            key=spider_profile(thick,c,m,u,H)
            R.setdefault(key,('s',c,tr))
    return 2*t+m,R
def recover(tr):
    if tr[0]=='empty':return 0
    if tr[0]=='v':return tr[1]
    if tr[0]=='s':return install(tr[1]) | (recover(tr[2])<<(2*sum(tr[1])))
    return recover(tr[2])|(recover(tr[3])<<tr[1])
def solve(T,k):
    """For nonempty promised input return (size, placement bit mask) or None."""
    n,R=table(T)
    assert n>0 and k>=0
    if k>=n:return None
    good=[s for s in R if least(*s[1:])>k]
    if not good:return None
    s=min(good,key=lambda a:a[0])
    return s[0],recover(R[s])
