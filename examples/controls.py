"""Required single-condition counterchecks, using the same first-gate examples."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import first_check as check
import profiles as dp

def check_controls():
    I=dp.union(dp.V,dp.V); K=dp.join(dp.V,dp.V)
    cat=check.catalogue(check.adj(dp.union(dp.V,K)))
    actual={check.direct(cat,d) for d in (1,2,4)}
    separate=tuple(map(max,zip(*actual)))
    assert actual=={(1,1,0),(1,0,1)} and separate==(1,1,1) and separate not in actual
    print('K1+K2 d=1 joint',sorted(actual),'infeasible splice',separate)
    assert not check.isfort(check.adj(K),{0})
    assert check.join_fort(check.adj(dp.V),check.adj(dp.V),{0},set(),True)
    print('K2 false one-sided singleton, outside degree=1')
    for H in (I,K):
        h=check.adj(H); d=1; B={0}; hd=check.direct(check.catalogue(h),d)
        val=dp.head(1,1,2,dp.universal(dp.graph(H)),hd)
        mut=dp.head(1,1,2,dp.universal(dp.graph(H)),hd,True)
        assert (val is not None)==(check.closed(h,B)=={0,1})
        assert (mut is not None)==check.isfort(h,B) and val!=mut
        print('head',H[0],'y=1,z=1,D_H=B={0}',val,'vs ordinary-fort',mut)
    T=dp.spider(True,3); e=check.adj(T); cat=check.catalogue(e)
    assert check.isfort(e,{3,4,5})
    p=3-1; wrong=min(2,3)-1
    assert p==2 and wrong==1
    print('thick t=3, all clique in F: correct P',p,'premature cap',wrong)
    failures=check.failures(e); diffs=[]
    for d in range(64):
        c=dp.counts(3,d); H=(0,None,None)
        P=dp.spider_profile(True,c,0,False,H)
        W=dp.spider_profile(True,c,0,False,H,True)
        bad=min(((d&w).bit_count() for f,w in cat if (f>>3).bit_count()!=1),default=None)
        assert bad==W[2] and P[2]==failures[d] and P==check.direct(cat,d)
        if P!=W:diffs.append((d,P,W))
    assert len(diffs)==56 and diffs[0]==(1,(1,None,0),(1,None,1))
    assert (14,62) in cat and check.propagation(e,{0})=={0,4,5}
    print('thick t=3 empty head y=1 mutation: differing D',len(diffs),'first',diffs[0],
          'F={1,2,3}, N[F]={1,2,3,4,5}, closure={0,4,5}')
    for t in (False,True):
        T=dp.spider(t,2,dp.spider(not t,2))
        ref=check.failures(check.adj(T))
        for k in (0,2,3,5,6,8,2**100):
            target=min((i.bit_count() for i,a in enumerate(ref) if a>k),default=None)
            result=dp.solve(T,k)
            assert (target is None)==(result is None)
            if result:
                m,d=result
                assert m==target==d.bit_count() and ref[d]>k
    print('nested recovered solve checks 14/14')
    print('PASS')
if __name__=='__main__':check_controls()
