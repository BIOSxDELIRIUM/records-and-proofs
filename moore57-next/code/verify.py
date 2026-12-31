"""Fresh Lean replay of the eleven endpoints and auxiliary results.

With the dependencies from lake-manifest.json installed:
    lake env python3 verify.py
Or supply --deps /path/to/the/dependency/path/file in a prebuilt installation.
Append --nanoda if leanexport and nanoda_bin are on PATH.
"""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,tempfile,time
from pathlib import Path
from graphlib import TopologicalSorter
ROOT=Path(__file__).resolve().parent
def demand(b,why):
    if not b:raise RuntimeError(why)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def replay(args):
    src=json.loads((ROOT/'sources.json').read_bytes())
    decl=(ROOT/'declarations.txt').read_text().strip().splitlines()
    demand(len(decl)==len(set(decl))==49,'unexpected theorem set')
    order=list(TopologicalSorter({m:v['imports'] for m,v in src.items()}).static_order())
    demand(len(order)==71 and order[-1]=='Results','unexpected dependency set')
    for m in order:
        p=ROOT/(m+'.lean')
        demand(p.is_file() and not p.is_symlink() and sha(p)==src[m]['sha256'], 'changed: '+m)
        demand(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|run_cmd)\b',p.read_text()), 'unchecked term: '+m)
    more=json.loads((ROOT/'supplement.json').read_bytes())
    if not args.core:
        for m,h in more['modules'].items():
            p=ROOT/(m+'.lean')
            demand(p.is_file() and sha(p)==h and not p.is_symlink(), 'source changed: '+m)
            demand(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|run_cmd)\b',p.read_text()), 'unchecked term: '+m)
            order.append(m);src[m]=dict(sha256=h)
        decl+=more['names']
        demand(len(order)==78 and len(set(decl))==57 and order[-1]=='Full','incomplete supplement')
    if args.check_only:
        print('Source hashes match. No proof replay requested.');return
    if args.deps: raw=args.deps.read_text().strip()
    else: raw=os.environ.get('LEAN_PATH','')
    paths=[str(Path(x).resolve()) for x in raw.split(os.pathsep) if x and '/.lake/packages/' in str(Path(x).resolve()).replace('\\','/')]
    demand(any('mathlib' in x for x in paths),'use lake env with Mathlib v4.36.0')
    version=subprocess.check_output(['lean','--version'],text=True,cwd=ROOT).strip()
    demand('4.36.0' in version,version)
    out=Path(tempfile.mkdtemp(prefix='lean-'+str(len(order))+'-',dir=args.out.resolve() if args.out else None))
    env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(out)]+paths), LEAN_NUM_THREADS='1', RAYON_NUM_THREADS='1')
    print('Clean build',out,flush=True)
    logs={}
    for i,m in enumerate(order,1):
        t=time.perf_counter()
        p=ROOT/(m+'.lean')
        demand(sha(p)==src[m]['sha256'],'changed during build')
        run=subprocess.run(['lean','-j1','-M4800','-o',str(out/(m+'.olean')),p.name],
            cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (out/(m+'.log')).write_text(run.stdout)
        demand(not run.returncode and 'sorryAx' not in run.stdout,run.stdout[-1500:])
        logs[m]=dict(seconds=round(time.perf_counter()-t,3),source=sha(p))
        print(i,m,logs[m]['seconds'],flush=True)
    text=(out/'Results.log').read_text()
    if not args.core:text+=(out/'Full.log').read_text()
    for name in decl:
        found=re.search("'"+re.escape(name)+r"' depends on axioms: \[(.*?)\]",text)
        demand(found and set(found[1].split(', '))<={'propext','Classical.choice','Quot.sound'},'unexpected axiom report: '+name)
    z=subprocess.run(['lean','-j1','-M3500','Negative.lean'],cwd=ROOT,env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (out/'Negative.log').write_text(z.stdout)
    demand(z.returncode and z.stdout.count("error: Type mismatch")==12 and z.stdout.count("error")==12,
           'altered claims did not all fail as expected: '+z.stdout[-750:])
    mutations=12
    if not args.core:
        z=subprocess.run(['lean','-j1','-M3500','ExtraNegative.lean'],cwd=ROOT,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (out/'ExtraNegative.log').write_text(z.stdout)
        demand(z.returncode and z.stdout.count('error: Type mismatch')==8 and z.stdout.count('error:')==8,
            'altered supplement claims did not all fail: '+z.stdout[-650:])
        mutations+=8
    data=dict(toolchain=version,modules=len(order),theorems=len(decl),mutations=mutations,source_index=sha(ROOT/'sources.json'),
              targets=sha(ROOT/'declarations.txt'),supplement_index=None if args.core else sha(ROOT/'supplement.json'),checks=logs)
    if args.nanoda:
        mod=order[-1]
        shutil.copyfile(ROOT/(mod+'.lean'),out/(mod+'.lean'))
        y=subprocess.run([sys.executable,'-IB',str(ROOT/'verify_kernel.py'),mod,*decl],
                     cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (out/'Replay.log').write_text(y.stdout)
        demand(not y.returncode,y.stdout[-800:])
        kernel=json.loads((out/(mod+'.receipt.json')).read_bytes())
        demand(kernel['status']==0 and kernel['declarations']==decl,'incomplete kernel replay')
        data['nanoda']=kernel
    (out/'audit.json').write_text(json.dumps(data,indent=2)+'\n')
    print('PASS',len(order),'modules,',len(decl),'named declarations,',mutations,'negative controls',
          data.get('nanoda',{}).get('result',''),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--deps',type=Path)
    a.add_argument('--out',type=Path)
    a.add_argument('--core',action='store_true',help='reproduce just the original 71-module run')
    a.add_argument('--nanoda',action='store_true')
    a.add_argument('--check-only',action='store_true')
    replay(a.parse_args())
