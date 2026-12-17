#!/usr/bin/env python3
"""Check release integrity and optionally replay Lean from source. Python 3.10+."""
import argparse, csv, hashlib, os, re, subprocess, sys, tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from threading import Lock
from pathlib import Path
ROOT = Path(__file__).resolve().parent
REV = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
def require(condition, message):
    if not condition: raise RuntimeError(message)
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def output(args, cwd=ROOT, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()
def manifest():
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        h, name = line.split('  ', 1)
        require(sha(ROOT/name)==h, 'SHA-256 mismatch: '+name)
    mods = (ROOT/'MODULES.txt').read_text().splitlines()
    require(len(mods)==len(set(mods))==133, 'Module inventory mismatch')
    require(set(mods)=={p.stem for p in (ROOT/'src').glob('*.lean')}, 'Unexpected source inventory')
    seen=set()
    for m in mods:
        src=(ROOT/'src'/f'{m}.lean').read_text()
        require(not re.search(r'\b(sorry|admit|sorryAx|native_decide)\b|^\s*axiom\b',src,re.M),f'Forbidden source token: {m}')
        for dep in re.findall(r'^import\s+([^\n]+)',src,re.M):
            require(dep.startswith('Mathlib.') or dep=='Mathlib' or dep in seen, f'Unresolved or out-of-order import: {m} -> {dep}')
        seen.add(m)
    with (ROOT/'ARTICLE_MAP.tsv').open(encoding='utf-8',newline='') as f: rows=list(csv.DictReader(f,delimiter='\t'))
    links=[n for r in rows for n in r['Lean declarations'].split(' | ')]
    require(len(rows)==16 and len(links)==120 and len(set(links))==117,'Article map count mismatch')
    for r in rows: require(set(r['Formal modules'].split(' | '))<=seen,'Missing mapped module')
    with (ROOT/'evidence'/'Archived_types_and_axioms.tsv').open(encoding='utf-8',newline='') as f:
        expected={r['Lean declaration (release identifiers)']:r for r in csv.DictReader(f,delimiter='\t')}
    require(set(expected)==set(links),'Evidence inventory mismatch')
    require(all(set(r['Archived axioms'].split(', '))- {''} <=ALLOWED for r in expected.values()),'Unexpected archived axiom')
    require(set(re.findall(r'^#check @([^\n]+)',(ROOT/'VerifyArticle.lean').read_text(),re.M))==set(links),'Query inventory mismatch')
    print('Integrity PASS: 133 modules, 120 links, 117 distinct declarations.')
    return mods,expected

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--integrity-only',action='store_true',help='check hashes and inventory; does not compile Lean')
    p.add_argument('--mathlib',default=os.environ.get('MATHLIB_DIR'),help='absolute path to the pinned Mathlib checkout')
    p.add_argument('--prepare',action='store_true',help='build imported Mathlib modules first; may require network and time')
    p.add_argument('--article',type=Path,help='optional PDF to compare with the exact manuscript hash')
    p.add_argument('--jobs',type=int,default=1,help='parallel Lean processes (each imports Mathlib); default 1')
    args=p.parse_args(); require(args.jobs>=1,'--jobs must be positive'); mods,expected=manifest()
    if args.article:
        require(sha(args.article)==(ROOT/'ARTICLE_SHA256.txt').read_text().split()[0],'Article SHA-256 mismatch')
        print('Article SHA-256 matches.')
    if args.integrity_only:
        print('No Lean compilation performed.');return
    require(args.mathlib,'Use --mathlib /absolute/path/to/mathlib4 or set MATHLIB_DIR.')
    math=Path(args.mathlib).resolve()
    require(output(['git','rev-parse','HEAD'],math)==REV,'Wrong Mathlib revision')
    require(sha(math/'lake-manifest.json')==sha(ROOT/'Mathlib-lake-manifest.json'),'Mathlib dependency manifest differs')
    require(not output(['git','status','--porcelain','--untracked-files=no'],math),'Tracked files in Mathlib checkout have been modified')
    version=output(['lean','--version'])
    require('4.19.0' in version and '6caaee842e94' in version,'Wrong Lean version: '+version)
    if args.prepare:
        imports=(ROOT/'MATHLIB_IMPORTS.txt').read_text().splitlines()
        subprocess.run(['lake','build',*['+'+m for m in imports]],cwd=math,check=True)
    leanpath=output(['lake','env','printenv','LEAN_PATH'],math)
    paths=[str((math/x).resolve()) if not Path(x).is_absolute() else x for x in leanpath.split(os.pathsep) if x]
    # Fresh project object directory. Mathlib objects are provided by the pinned checkout.
    work=Path(tempfile.mkdtemp(prefix='erdos33-lean-replay-')); build=work/'objects'; build.mkdir(); logs=work/'logs'; logs.mkdir()
    print('Replay output:',work,flush=True)
    env=os.environ.copy(); env['LEAN_PATH']=os.pathsep.join([str(build),*paths]);env['LEAN_NUM_THREADS']='2'
    (logs/'environment.txt').write_text(version+'\n'+REV+'\n'+output(['lake','--version'])+'\n')
    lock=Lock()
    def run(mod,src,compile=True):
        cmd=['lean','-j1']+(['-o',str(build/(mod+'.olean'))] if compile else [])+[src.name]
        with (logs/(mod+'.log')).open('wb') as f:
            r=subprocess.run(cmd,cwd=src.parent,env=env,stdout=f,stderr=subprocess.STDOUT)
        with lock:
            with (logs/'exit_codes.txt').open('a') as f: f.write(f'{mod} EXIT {r.returncode}\n')
            print(f'{mod} EXIT {r.returncode}',flush=True)
        require(r.returncode==0,f'Lean failed; see {logs/(mod+".log")}')
    sources={m:ROOT/'src'/f'{m}.lean' for m in mods}
    graph={m:set(re.findall(r'^import\s+(\S+)',p.read_text(),re.M)) & sources.keys() for m,p in sources.items()}
    todo=list(mods); done=set(); running={}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while todo or running:
            for m in list(todo):
                if len(running)>=args.jobs: break
                if graph[m]<=done:
                    todo.remove(m); running[pool.submit(run,m,sources[m])]=m
            require(bool(running),'No ready module; broken dependency graph')
            for f in wait(running,return_when=FIRST_COMPLETED).done:
                f.result(); done.add(running.pop(f))
    run('VerifyArticle',ROOT/'VerifyArticle.lean',False)
    raw=(logs/'VerifyArticle.log').read_text()
    found=dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",raw,re.M))
    require(set(found)==set(expected),'Lean declaration query mismatch')
    mismatches=[]
    for n,r in expected.items():
        require(set(found[n].split(', '))-{''}<=ALLOWED,'Unexpected axiom: '+n)
        require(set(found[n].split(', '))==set(r['Archived axioms'].split(', ')),'Archived axiom set differs: '+n)
        start=re.search(r'^@?'+re.escape(n)+r'(?=\s|\.)',raw,re.M)
        require(start is not None,'Missing printed type: '+n)
        end=raw.index("'"+n+"'",start.start()); typ=' '.join(raw[start.start():end].split())
        if typ!=r['Archived type (identifiers normalized)']:mismatches.append(n)
    require(re.search(r'KERNEL_ROOTS=\d+ UNION=\[',raw) is not None,'Missing all-root axiom traversal')
    if mismatches:
        (logs/'type_review.txt').write_text('\n'.join(mismatches)+'\n')
        raise RuntimeError('Compilation and axiom checks passed, but printed types differ; inspect '+str(logs/'type_review.txt'))
    print('REPLAY PASS: source compilation, all mapped types and allowed axioms.')
    print('Results:', logs)
if __name__=='__main__':
    try: main()
    except (RuntimeError,subprocess.CalledProcessError,OSError) as exc:
        print('FAILED:',exc,file=sys.stderr);sys.exit(1)
