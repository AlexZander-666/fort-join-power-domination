"""Labeled front-end regressions. The oracle exhausts the original failure sets."""
import itertools
import sys
import json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import profiles as dp
import first_check as ref
import solver as s


def corpus():
    V=dp.V
    I=dp.union(V,V)
    E=dp.join(V,V)
    yield E
    yield dp.join(V,dp.union(V,I))
    yield I
    for h in (dp.EMPTY,V,I,E):
        for t,th in itertools.product([2,3],[False,True]):
            yield dp.spider(th,t,h)
    yield dp.spider(False,2,dp.spider(True,2))
    yield dp.spider(True,2,dp.spider(False,2))
    yield dp.join(I,I)
    yield dp.union(I,E)
    yield dp.join(dp.spider(False,2),I)


def postfix(T,names):
    if T==dp.EMPTY:
        assert not names
        return []
    if T==dp.V:
        assert len(names)==1
        return [['v',*names]]
    if T[0] in ('j','u'):
        p=len(ref.adj(T[1]))
        return postfix(T[1],names[:p])+postfix(T[2],names[p:])+[['join' if T[0]=='j' else 'union']]
    _,th,t,H=T
    return postfix(H,names[2*t:])+[['thick' if th else 'thin',names[:t],names[t:2*t],H!=dp.EMPTY]]


def original_mask(names,vertices):
    assert len(vertices)==len(set(vertices)) and set(vertices)<=set(names)
    return sum(1<<names.index(x) for x in vertices)


def run(T,ordinal):
    e=ref.adj(T)
    n=len(e)
    names=[f'组{ordinal}／点{n-1-i} λ' for i in range(n)]
    commands=postfix(T,names)
    nodes=s.plan(commands)
    tables,graph=s.build(nodes)
    assert [ref.subset(n,m) for m in graph]==e
    root=tables[-1]
    cat=ref.catalogue(e)
    failures=ref.failures(e)
    records={ref.direct(cat,d) for d in range(1<<n)}
    assert len(records)==len(root.active) and records=={k for _,k in root.rows()}
    for i,row in root.rows():
        d=original_mask(names,s.backtrack(nodes,tables,i))
        assert s.location(n,row)==i
        assert ref.direct(cat,d)==row
        assert failures[d]==min(x for x in row[1:] if x is not None)
    tests=list(range(n+2))+[1<<100]
    for k in tests:
        bits='0'*9+bin(k)[2:]
        assert s.bounded(bits,n)==min(k,n)
        expected=min((d.bit_count() for d,q in enumerate(failures) if q>k),default=None)
        answer=s.optimum(nodes,tables,min(k,n))
        if expected is None:
            assert answer is None
        else:
            d=original_mask(names,answer['vertices'])
            assert d.bit_count()==answer['size']==expected and failures[d]>k
        if k in {0,2,n,1<<100}:
            assert s.solve({'k':bits,'tree':commands})==answer
    return len(records),len(tests),1<<n,3**n


def exceptional():
    bad=[{}, {'k':1,'tree':[['v','x']]},{'k':'','tree':[['v','x']]},
            {'k':'1102','tree':[['v','x']]},{'k':'0','tree':[]}]
    for tree in [
        [['join']], [['v','x'],['v','y']], [['v','x'],['v','x'],['union']],
        [['v',None]], [['v','']], [['v','x'],['join']],
        [['thin',['a'],['b'],False]], [['thick',['a','b'],['c'],True]],
        [['thin',['a','b'],['c','d'],True]], [['thick',['a','a'],['c','d'],False]],
        [['thin',['a','b'],['c','d'],1]], [['bad','x']]]:
        bad.append({'k':'10101','tree':tree})
    for case in bad:
        try:
            s.solve(case)
        except ValueError:
            continue
        raise AssertionError(case)
    front=['v','label']
    assert s.solve({'k':'0'*100001,'tree':[front]})=={'size':1,'vertices':['label']}
    assert s.solve({'k':'0'*100001+'1','tree':[front]}) is None
    assert s.solve({'k':'1'+'0'*100001,'tree':[front]}) is None
    assert s.bounded('0'*100001+'101',10)==5
    assert s.code(None)!=s.code(0)
    # Test the deep-stack path without allocating large tables merely for a guard.
    deep=[['v','0']]
    for i in range(1,1100):
        deep.extend([['v',str(i)],['union']])
    assert s.solve({'k':'1'*16,'tree':deep}) is None
    # Lower Python's recursion limit for the full DP check on an unbalanced input.
    prev=sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(60)
        ans=s.solve({'k':'0','tree':deep[:2*72-1]})
    finally:
        sys.setrecursionlimit(prev)
    assert ans['size']==72 and set(ans['vertices'])=={str(i) for i in range(72)}
    return len(bad)


def main():
    if not __debug__:
        raise RuntimeError("requires assertions")
    checks=[run(T,j) for j,T in enumerate(corpus())]
    result=tuple(sum(x) for x in zip(*checks))
    assert len(checks)==24 and result[0]==292 and result[2:]==(2392,49752)
    print('labeled corpus, root witnesses, k queries, placements, failures',len(checks),*result)
    print('malformed rejected',exceptional(),'long bitstrings 4, deep guard 1100, full height 72 at recursion limit 60')
    for name in ['example.json','spider.json']:
        print(name,s.solve(json.loads(Path(name).read_text())))
    print('PASS')


if __name__=='__main__':
    main()
