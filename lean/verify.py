"""Cold serial source check, theorem type and axiom audit, then kernel replay.

Run with python3 -IB verify.py in this directory. No dependency fetch or
installation. All generated files stay in a new subdirectory of this one.
"""
from pathlib import Path
import subprocess as sp
import re, os, datetime as dt, hashlib, tempfile, sys
if __debug__ is False:
    raise RuntimeError("assertions required")
src = Path(__file__).resolve().parent
os.chdir(src)
os.umask(0o077)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def timestamp():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec='milliseconds')
def note(*a):
    print(timestamp(), *a, flush=True)
modules = """Counts Forcing AllOrders Profile Parts Binary Head SpiderGraph Cells Tables
Tree Relabel Enumeration FiniteTest Numeric Paint Program JoinFormula Work BitsInput
Bounds Cost Stream Address Pointers Trace MeterGraph MeterSpace MeterSweep MeterTable MeterRoot MeterBuild MeterSolve MeterExact Contract Release""".split()
sources = [m+'.lean' for m in modules]
assert set(sources) == {p.name for p in src.glob("*.lean")}
workspace = Path(tempfile.mkdtemp(dir=src,prefix='fresh-'))
note('clean split',workspace.name)
for d in ['tmp','logs','build']:
    (workspace/d).mkdir()
names, all_decls = [], []
checks = ['Robust','Power','Fort','Clears','Finish','Winning','goodPair','Tree',
    'Corresponds','Tree.program','Row.join','Row.union','Row.sp','Tree.recorded',
    'Tree.visits','Tree.localWork','Tree.aggregate','Tree.bitCharge',
    'Tree.spaceCharge','Tree.tapeCharge','width','solveBits','Execution','Tree.post','RootRun','Filled','Metered','JoinClaim','TreeClaim','EveryRun']
import json
pins={x["name"]:x["rev"] for x in json.loads((src/"lake-manifest.json").read_text())["packages"]}
assert pins==dict(z.split() for z in (src/"versions.txt").read_text().splitlines()[1:])
source_hashes = {}
for ix,name in enumerate(sources):
    p=src/name
    data=p.read_text()
    bad=r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern|run_tac|elab|macro|set_option|opaque|sorryAx|trustCompiler)\b'
    assert not re.search(bad,data),name
    for dep in re.findall('^import (.+)$',data,re.M):
        assert dep.startswith('Mathlib.') or dep in modules[:ix], (name,dep)
    ns=re.findall(r'^(?:theorem|lemma) ([\w.\x27]+)',data,re.M)
    names.extend(ns)
    decl=re.findall(r'^(?:def|abbrev|structure|inductive|theorem|lemma) ([\w.\x27]+)',data,re.M)
    all_decls.extend(decl)
    note('source',name,sha(p),len(ns),'theorems')
    source_hashes[name]=sha(p)
    (workspace/name).write_bytes(p.read_bytes())
    assert sha(workspace/name)==source_hashes[name]
assert len(set(all_decls))==len(all_decls)
assert set(checks)<=set(all_decls)
assert {'factor_formula','named_solution','recover_answer','arbitrary_forces','trace_exists',
    'robust_iff','head_test_iff','spider_stat','join_stat','union_stat','solve_join_bits',
    'work_bound','tape_cap','spider_read'}<=set(names)
audit=['import Release','']
audit.extend(f'#print Placement.{n}' for n in checks)
audit.extend(f'#check Placement.{n}' for n in all_decls)
audit.extend(f'#print axioms Placement.{n}' for n in all_decls)
(workspace/'Audit.lean').write_text('\n'.join(audit)+'\n')
(workspace/'inputs.sha256').write_text(''.join(f'{h}  {n}\n' for n,h in source_hashes.items()))
note('theorems',len(names),'named declarations',len(all_decls),'Audit.lean',sha(workspace/'Audit.lean'))
os.chdir(workspace)
env=sp.check_output(['bash','-ec','source "$1"; env -0','verify',str(src/'env.sh')])
env=dict(entry.split('=',1) for entry in env.decode().split('\0') if entry)
assert Path(env['LEAN_PATH'].split(':')[0])==workspace/'build'
assert all(Path(x).is_dir() for x in env['LEAN_PATH'].split(':'))
assert not list(Path("build").iterdir())
assert str(src/'build') not in env['LEAN_PATH'].split(':')
deps=Path(os.getenv('DEPS',str(src/'.lake/packages')))
expected=(src/'versions.txt').read_text().splitlines()
version=sp.check_output(['lean','--version'],env=env,text=True).strip()
assert 'version 4.33.1' in version and expected[0].split('commit ')[1].split(',')[0] in version, version
for line in expected[1:]:
    pkg,rev=line.split()
    actual=sp.check_output(['git','-C',str(deps/pkg),'rev-parse','HEAD'],env=env,text=True).strip()
    assert actual==rev,(pkg,actual,rev)
note('pinned',version,'deps',len(expected)-1)
def check(cmd,basename):
    log=Path('logs')/(basename+'.log')
    note('run',*cmd)
    with log.open('x') as f:
        p=sp.run(['nice','-n','10','/usr/bin/time','-f','wall=%e user=%U sys=%S peak_KiB=%M',*cmd],
                 stdout=f,stderr=sp.STDOUT,env=env)
    text=log.read_text()
    note('exit',p.returncode,basename,sha(log),text.splitlines()[-1])
    if p.returncode or re.search(r'(?m)^(?:.*:\d+:\d+: )?(?:error|warning):',text):
        print(text[-2000:],flush=True)
        raise ValueError((basename,p.returncode))
    return text
for m in modules:
    check(['lean','-j1','-DwarningAsError=true','-o','build/'+m+'.olean',m+'.lean'],'compile-'+m)
    assert Path('build/'+m+'.olean').is_file()
auditLog=check(['lean','-j1','-DwarningAsError=true','Audit.lean'],'audit')
hits=re.findall(r"'Placement\.([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",auditLog)
assert len(hits)==len(all_decls) and sorted(n for n,ax in hits)==sorted(all_decls), (len(hits),len(all_decls))
used=set()
for n,ax in hits:
    if not ax:continue
    items=set(t.strip() for t in ax.split(','))
    assert items<={'propext','Classical.choice','Quot.sound'}, (n,ax)
    used|=items
note('audit OK',len(hits),'listed',len(names),'theorems',sorted(used))
for m in modules:
    log=check(['leanchecker','-v',m],'replay-'+m)
    assert re.findall('^replaying (.*)$',log,re.M)==[m],m
for n,h in source_hashes.items():
    assert h==sha(src/n)==sha(Path(n)),n
note('PASS serial compilation and replays',len(modules),'each')
