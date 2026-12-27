"""Exercise only the join cases of the registered corpus, using no tree to build either factor."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import first_check as ref
from solver_check import corpus, original_mask
from join_solver import factor,combine,extract
from solver import product_table


def build_factor(tree,tag):
    adj=ref.adj(tree)
    names=[f"{tag}-{i}" for i in range(len(adj))]
    spec={'vertices':names,'edges':[[names[i],names[j]] for i,r in enumerate(adj) for j in r if i<j]}
    t=factor(spec)
    cat=ref.catalogue(adj)
    assert {ref.direct(cat,d) for d in range(1<<len(adj))}=={k for _,k in t.table.rows()}
    for i,key in t.table.rows():
        assert key==ref.direct(cat,original_mask(names,extract(t,i)))
    return t


def check(t):
    graph=ref.adj(t)
    n=len(graph)
    left=build_factor(t[1],'left')
    right=build_factor(t[2],'right')
    parent=product_table(left.table,right.table,True)
    names=left.labels+right.labels
    cat=ref.catalogue(graph)
    all_fail=ref.failures(graph)
    assert {ref.direct(cat,d) for d in range(1<<n)}=={k for _,k in parent.rows()}
    for idx,key in parent.rows():
        i,j=parent.slots[idx][1]
        d=original_mask(names,extract(left,i)+extract(right,j))
        assert ref.direct(cat,d)==key
    trials=list(range(n+2))+[1<<100]
    for k in trials:
        direct={d.bit_count() for d,v in enumerate(all_fail) if v>k}
        via_formula={a+b for _,(a,_,u) in left.table.rows() for _,(b,_,v) in right.table.rows()
                if a+b>k and (u is None or u+b>k) and (v is None or v+a>k)}
        assert direct==via_formula
        for x,y in [(left,right),(right,left)]:
            result=combine(x,y,'000'+bin(k)[2:])
            if not direct:
                assert result is None
            else:
                d=original_mask(names,result['vertices'])
                assert all_fail[d]>k and min(direct)==result['size']==d.bit_count()
    return len(parent.active), len(trials), len(all_fail), 3**n


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("requires assertions")
    results=[check(t) for t in corpus() if t[0]=='j']
    print('join cases, parent rows, all-size queries in both orders, placements, failures',
          len(results),*(sum(col) for col in zip(*results)))
    print('PASS')
