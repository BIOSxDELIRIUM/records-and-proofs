"""Verify manifest, final Lean provenance and all saved compressed lower witnesses. Python 3.9+."""
import gzip,hashlib,json,sys,subprocess
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
from witnesses import ROWS,validate,require
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    files={}
    for line in (D/'SHA256SUMS').read_text().splitlines():
        h,s=line.split('  ',1);q=Path(s)
        require(not q.is_absolute() and '..' not in q.parts and s not in files,'invalid manifest entry')
        require(not (D/q).is_symlink() and (D/q).is_file() and sha(D/q)==h,'digest mismatch '+s)
        files[s]=h
    src=D/'code';final=D/'checks/final'
    audit=json.loads((final/'audit.json').read_bytes())
    n=json.loads((final/'Full.receipt.json').read_bytes())
    require(n==audit['nanoda'] and n['status']==0 and n['count']==32840,'kernel receipt')
    require(audit['theorems']==len(n['declarations'])==57 and audit['mutations']==20,'targets')
    require(audit['source_index']==sha(src/'sources.json') and audit['supplement_index']==sha(src/'supplement.json'),'stale index')
    names=(src/'declarations.txt').read_text().splitlines()+json.loads((src/'supplement.json').read_bytes())['names']
    require(names==n['declarations'],'declaration list')
    require(len(audit['checks'])==78,'unverified module')
    for k,v in audit['checks'].items():
        require(k.isidentifier() and v['source']==sha(src/(k+'.lean')),'stale module '+k)
    subprocess.run([sys.executable,'-IB',str(src/'verify.py'),'--check-only'],check=True)
    print('Integrity:',len(files),'files in manifest. The kernel receipt refers to these 78 source files.')
    record=json.loads((D/'checks/witnesses.json').read_text())
    count=0
    for i,(m,n,v) in enumerate(ROWS):
        blob=gzip.decompress((D/'witnesses'/f'K{m}_{n}.json.gz').read_bytes())
        expected=record['results'][i]
        require(hashlib.sha256(blob).hexdigest()==expected['graph_and_rows_sha256'],'uncompressed digest')
        x=json.loads(blob)
        for tag in ('adjacency','closed_rows'):
            require(all(row==sorted(set(row)) and all(type(p)==int for p in row) for row in x[tag]),'unsorted or repeated vertex labels')
        r=validate(m,n,v,[set(b) for b in x['adjacency']],[set(a) for a in x['closed_rows']],expected['row_size']-1,expected['partial_size'])
        require(r==expected,'lower witness '+str(n))
        count+=2*r['pairs_per_test']
    require(count==114308528==record['pair_tests'],'pair count')
    print('PASS. Verified 11 saved graphs and their covering rows,',count,'pair checks.')
    print('To compile the proofs, use the separate Lean command in README.md.')
if __name__=='__main__':main()
