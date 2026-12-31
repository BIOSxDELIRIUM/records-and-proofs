"""Independent Nanoda replay of the declarations named on the command line."""
from pathlib import Path
import subprocess, hashlib, json, re, sys

dest = Path.cwd()
module = sys.argv[1]
decl = sys.argv[2:]
assert decl
export_path = dest / (module + '.export')
with export_path.open('wb') as out:
    subprocess.run(['leanexport', module, '--', *decl], check=True, stdout=out)
with export_path.open('rb') as stream:
    h = hashlib.sha256()
    for block in iter(lambda: stream.read(1024*1024), b''):
        h.update(block)
    digest = h.hexdigest()
conf = dict(export_file_path=str(export_path), use_stdin=False,
            permitted_axioms=['propext','Classical.choice','Quot.sound'],
            unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
            pp_declars=decl, pp_to_stdout=True, print_success_message=True)
config_path = dest / (module + '.nanoda.json')
config_path.write_text(json.dumps(conf, indent=2)+'\n')
p = subprocess.run(['nanoda_bin', str(config_path)],capture_output=True, text=True)
log = p.stdout+p.stderr
(dest / (module + '.nanoda.log')).write_text(log)
summary = re.search(r'Checked (\d+) declarations with no errors', log)
if p.returncode or not summary:
    print(log[-1000:])
    raise SystemExit(1)
receipt = dict(module=module, declarations=decl, export_size=export_path.stat().st_size,
               export_sha256=digest, source_sha256=hashlib.sha256(Path(module+'.lean').read_bytes()).hexdigest(),
               permitted_axioms=conf['permitted_axioms'], count=int(summary[1]),
               result=summary[0], status=p.returncode)
(dest / (module + '.receipt.json')).write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt))
