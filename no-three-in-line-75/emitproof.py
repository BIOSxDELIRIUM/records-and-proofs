"""Turn a grid witness into a small Lean file with independent kernel checks.
Only the listed coordinates are used. No result from any external checker enters the proof."""
import json,sys
from pathlib import Path

n=int(sys.argv[1]) if len(sys.argv)>1 else 75
points=json.loads(Path(f'data/n{n}.json').read_text())['points']
m=len(points)
if not (m==2*n and all(isinstance(x,int) and isinstance(y,int) and 0<=x<n and 0<=y<n for x,y in points)):raise ValueError()
f=Path(f'Grid{n}.lean').open('w')
def put(s):print(s,file=f)
put(f"""import Geometry
/- Full upper and lower bound for the {n} by {n} square.
The Bielefeld configuration is given below in zero-based coordinates.
No external computation is assumed by the theorem. -/
namespace N{n}
open Grid
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false

def L{m} : List P := []
theorem clean{m} : Fits {n} L{m} := by simp [Fits, Free, L{m}]
""")
for i,(x,y) in reversed(list(enumerate(points))):
    put(f'def L{i} : List P := ({x},{y}) :: L{i+1}')
    put(f'theorem clean{i} : Fits {n} L{i} := addpoint (p:=({x},{y})) (L:=L{i+1}) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean{i+1}')
put(f"""
theorem fits : Fits {n} L0 := clean0

theorem exact_value :
    (∃ L : List P, Fits {n} L ∧ L.length = {m}) ∧
    (∀ L : List P, Fits {n} L → L.length ≤ {m}) :=
  ⟨⟨L0, fits, by decide +kernel⟩, fun L h => upper {n} L h⟩
#print axioms exact_value
end N{n}
""")
f.close()
