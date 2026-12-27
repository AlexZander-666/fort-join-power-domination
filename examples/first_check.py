"""Reference definitions use explicit vertex sets. No external libraries."""
import sys, pathlib, datetime, hashlib, itertools, time
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
import profiles as dp

def stamp():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def subset(n,d):return {i for i in range(n) if d&(1<<i)}
def encode(X):return sum(1<<i for i in X)
def adj(T):
    if T==dp.V: return [set()]
    if T==dp.EMPTY:return []
    if T[0] in ['u','j']:
        a,b=adj(T[1]),adj(T[2]); p=len(a); q=len(b)
        e=a+[{p+i for i in r} for r in b]
        edges=itertools.product(range(p),range(p,p+q)) if T[0]=='j' else []
    else:
        _,th,t,h=T; a=adj(h); m=len(a)
        e=[set() for _ in range(2*t)]+[{2*t+i for i in r} for r in a]
        edges=list(itertools.combinations(range(t,2*t),2))
        edges+=list(itertools.product(range(t,2*t),range(2*t,2*t+m)))
        edges+=[(i,t+j) for i in range(t) for j in range(t) if (i!=j)==th]
    for i,j in edges:e[i].add(j);e[j].add(i)
    return e
def closed(e,X):return X.union(*(e[i] for i in X))
def propagation(e,X):
    marked=closed(e,X)
    while True:
        for i in sorted(marked):
            left=e[i]-marked
            if len(left)==1:
                marked.update(left);break
        else:return marked
def isfort(e,F):return bool(F) and all(len(r&F)!=1 for i,r in enumerate(e) if i not in F)
def catalogue(e):
    return [(f,encode(closed(e,F))) for f in range(1,1<<len(e))
            if isfort(e,F:=subset(len(e),f))]
def direct(cat,d):
    x=[d.bit_count(),None,None]
    for f,W in cat:
        j=min(2,f.bit_count()); v=(W&d).bit_count()
        if x[j] is None or v<x[j]:x[j]=v
    return tuple(x)
def failures(e):
    n=len(e); ok=[len(propagation(e,subset(n,i)))==n for i in range(1<<n)]
    assert not ok[0]
    answer=[]
    for d in range(1<<n):
        u=d; best=n+1
        while True:
            if not ok[d^u]:best=min(best,u.bit_count())
            if u==0:break
            u=(u-1)&d
        assert best<=d.bit_count()
        answer.append(best)
    return answer
def join_fort(e,g,f,h,loose=False):
    if f and h:
        return ((len(h)>=2 or len(closed(e,f))==len(e)) and
                (len(f)>=2 or len(closed(g,h))==len(g)))
    return (loose or len(f)+len(h)>=2) and (isfort(e,f) or isfort(g,h))
def audit_fort(T,e):
    """Test all F for legality as well as true neighborhoods, including nonminimizers."""
    n=len(e); local_diffs=0
    if T[0] in ('j','u'):
        a,b=adj(T[1]),adj(T[2]); p=len(a)
        for i in range(1<<n):
            F=subset(n,i); f=subset(p,i); h=subset(n-p,i>>p)
            if T[0]=='j':
                test=join_fort(a,b,f,h)
            else:
                test=bool(F) and (not f or isfort(a,f)) and (not h or isfort(b,h))
            assert test==isfort(e,F),(T,F)
        return 0
    _,th,t,H=T; h=adj(H); m=len(h)
    for i in range(1<<n):
        F=subset(n,i); B=subset(m,i>>(2*t)); z=min(len(B),2)
        y=sum(t<=j<2*t for j in F)
        valid=all(y+len(r&B)!=1 for j,r in enumerate(h) if j not in B)
        if y==1 and valid!=isfort(h,B):local_diffs+=1
        # Check outer charges on each singleton installation, no fort filtering of B here.
        for d in [0]+[1<<j for j in range(2*t)]:
            M=[[0]*4 for _ in range(4)]
            for j in range(t):
                a=int(j in F)+2*int(t+j in F)
                b=int(d==1<<j)+2*int(d==1<<(t+j))
                M[b][a]+=1
            out=dp.charge(th,M,z)
            assert (out is not None and valid)==isfort(e,F),(T,i,d,valid,out)
            if out is not None and valid:
                assert out==(min(2,len(F)),y,len(closed(e,F)&subset(n,d)))
    # Check each of the 3 x 3 head classes after minimizing over actual B.
    for d in range(1<<m):
        hd=direct(catalogue(h),d); u=dp.universal(dp.graph(H))
        for y,z in itertools.product(range(3),repeat=2):
            values=[]
            for b in range(1<<m):
                B=subset(m,b)
                if min(2,len(B))!=z:continue
                if all(y+len(r&B)!=1 for j,r in enumerate(h) if j not in B):
                    values.append(hd[0] if y else len(closed(h,B)&subset(m,d)))
            assert dp.head(y,z,m,u,hd)==min(values,default=None),(T,d,y,z,values)
    return local_diffs
def check(name,T):
    e=adj(T); n=len(e)
    assert tuple(map(encode,e))==dp.graph(T)
    cat=catalogue(e); fail=failures(e); ld=audit_fort(T,e)
    parent_diffs=0; directset=set(); memo={}
    if T[0]=='s':
        _,th,t,H=T; h=adj(H); u=dp.universal(dp.graph(H)); hc=catalogue(h)
    else:
        a,b=adj(T[1]),adj(T[2]); p=len(a);ac=catalogue(a);bc=catalogue(b)
    for d,f in enumerate(fail):
        P=direct(cat,d); directset.add(P)
        if T[0]=='s':
            c=dp.counts(t,d); hd=direct(hc,d>>(2*t))
            if (c,hd) not in memo:
                memo[c,hd]=[dp.spider_profile(th,c,len(h),u,hd,w) for w in (False,True)]
            out,bad=memo[c,hd];parent_diffs+=int(out!=bad)
        else:
            L=direct(ac,d%2**p); R=direct(bc,d>>p)
            out=dp.merge(T[0]=='j',L,R)
        assert out==P,(name,d,out,P)
        assert min(v for v in P[1:] if v is not None)==f,(name,d,P,f)
    size,records=dp.table(T)
    assert size==n and set(records)==directset,(name,records,directset)
    for key,tr in records.items():
        assert direct(cat,dp.recover(tr))==key and dp.recover(tr)<1<<n
    opt=[]
    for k in [*range(n+2),2**100]:
        target=min((d.bit_count() for d,g in enumerate(fail) if g>k),default=None)
        if n<=4:res=dp.solve(T,k)
        else:
            best=min((s for s in records if dp.least(*s[1:])>k),key=lambda r:r[0],default=None)
            res=(best[0],dp.recover(records[best])) if best is not None else None
        if res is None:assert target is None
        else:
            cost,d=res;assert cost==d.bit_count()==target and fail[d]>k
        opt.append(target)
    if name=='K2':assert opt[:3]==[1,2,None] and cat==[(3,3)]
    if name=='star':assert opt[:4]==[1,3,4,None]
    if name=='I2':assert direct(cat,3)==(2,1,2) and opt[:2]==[2,None]
    print(name,'n',n,'D',2**n,'Flegal',len(cat),'DU',3**n,'profiles',len(records),
          'k0..n+1,2^100',opt,'bad_y1_local',ld,'bad_parent_D',parent_diffs)
    return 1<<n,3**n,len(cat),len(records),ld,parent_diffs
def run():
    print('START',stamp(),'python',sys.version.split()[0]); start=time.process_time()
    for f in ['profiles.py','first_check.py']:
        print(f,hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest())
    V=dp.V; E=dp.EMPTY; U=dp.union; J=dp.join; S=dp.spider
    I=U(V,V); K=J(V,V)
    assert join_fort(adj(V),adj(V),{0},set(),True) and not isfort(adj(K),{0})
    print('K2 mutant: unilateral {0} would pass, actual outside neighbor count 1; same cost on N[F]=V.')
    for H in [I,K]:
        h=adj(H); B={0}; d=1
        assert (len(closed(h,B))==2)!=isfort(h,B)
        print('head y=1, B={0}, D_head={0}',H[0], 'true',len(closed(h,B))==2,
              'ordinary',isfort(h,B),'charge',1)
    tests=[('K2',K),('star',J(V,U(V,I))),('I2',I)]
    for hn,H in [('empty',E),('v',V),('I2',I),('K2',K)]:
        for t,th in itertools.product((2,3),(False,True)):
            T=S(th,t,H)
            if t==2 and th:
                p=[1,0,*range(2,len(adj(T)))]; thin=adj(S(False,2,H))
                assert all({p[j] for j in r}==thin[p[i]] for i,r in enumerate(adj(T)))
            tests.append((('thick' if th else 'thin')+str(t)+'-'+hn,T))
    tests += [('nestedA',S(False,2,S(True,2))),('nestedB',S(True,2,S(False,2))),
              ('joinI2I2',J(I,I)),('unionI2K2',U(I,K)),('joinSpiderI2',J(S(False,2),I))]
    v=[check(name,T) for name,T in tests]
    print('SUM cases D DU legalF profiles local_bad global_bad',len(v),*[sum(col) for col in zip(*v)])
    print('PASS',stamp(),'cpu_seconds',round(time.process_time()-start,5))
if __name__=='__main__':run()
