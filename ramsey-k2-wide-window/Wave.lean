import Kernel
/- Null vectors on a path satisfy f(i+1) = -f(i-1). -/
namespace BiRamsey.Adaptive
variable {V : Type} [DecidableEq V]

def advance : Int → Int → Nat → Int × Int
  | a,b,0 => (a,b)
  | a,b,n+1 => advance (-b) a n

def wave : V → List V → Int → Int → V → Int
  | x,[],a,_,z => if z=x then a else 0
  | x,y::t,a,b,z => if z=x then a else wave y t (-b) a z

theorem waveFirst (x : V) (t : List V) (a b : Int) : wave x t a b x = a := by
  cases t <;> simp [wave]

theorem waveLast {x : V} {t : List V} (nd : (x::t).Nodup) (a b : Int) :
    wave x t a b (lastV x t) = (advance a b (t.length+1)).2 := by
  induction t generalizing x a b with
  | nil => simp [wave,lastV,advance]
  | cons y t ih =>
    have ⟨n,h⟩ := List.nodup_cons.mp nd
    have ne : lastV y t ≠ x := fun e => n (e ▸ lastMem y t)
    rw [wave,lastV,List.length_cons,advance]
    simp only [ne,ite_false]
    exact ih h (-b) a

theorem waveZero {x z : V} {t : List V} (n : z ∉ x::t) (a b : Int) :
    wave x t a b z = 0 := by
  induction t generalizing x a b with
  | nil =>
    have ne : z ≠ x := by simpa using n
    simp [wave,ne]
  | cons y t ih =>
    have h : z ≠ x ∧ z ∉ y::t := by simpa only [List.mem_cons,not_or] using n
    simp [wave,h.1,ih h.2]

theorem waveLinear (x : V) (t : List V) (z : V) (r s a b c d : Int) :
    wave x t (r*a+s*c) (r*b+s*d) z =
      r*wave x t a b z + s*wave x t c d z := by
  induction t generalizing x a b c d with
  | nil =>
    simp only [wave];split <;> simp
  | cons y t ih =>
    simp only [wave];split
    · rfl
    rw [show -(r*b+s*d)=r*(-b)+s*(-d) by grind]
    exact ih y (-b) a (-d) c

theorem waveSelf (x : V) (t : List V) (z : V) (a : Int) :
    wave x t a a z = a*wave x t 1 1 z := by
  simpa using waveLinear x t z a 0 1 1 0 0

theorem wavePair (x : V) (t : List V) (z : V) (a b : Int) :
    wave x t a b z = a*wave x t 1 0 z + b*wave x t 0 1 z := by
  simpa using waveLinear x t z a b 1 0 0 1

namespace World
variable {W : World V} {f : V → Int}

theorem readChain (kf : W.Kernel f) {l x r : V} {t : List V}
    (h : W.Chain l x t r) (hl : l ∈ W.L) (hr : r ∈ W.L)
    (nd : (x::t).Nodup) (sub : x::t ⊆ W.L) :
    (f r, f (lastV x t)) = advance (f x) (f l) (t.length+1) ∧
      ∀ z ∈ x::t, f z = wave x t (f x) (f l) z := by
  have hx := sub (show x ∈ x::t by simp)
  induction t generalizing x l with
  | nil =>
    have he := kf.neighbours h hl hx hr
    have e : f r = -f l := by omega
    simp [e,lastV,advance,wave]
  | cons y t ih =>
    have st : y::t ⊆ W.L := fun _ hz => sub (List.mem_cons.mpr (Or.inr hz))
    have hy := st (show y ∈ y::t by simp)
    have ⟨nx,nt⟩ := List.nodup_cons.mp nd
    rw [Chain] at h
    have he := kf.neighbours h.1 hl hx hy
    have e : f y = -f l := by omega
    have hs := ih h.2 hx nt st hy
    constructor
    · rw [lastV,List.length_cons,advance,←e];exact hs.1
    intro z hz
    rcases List.mem_cons.mp hz with h0|h0
    · subst z;rw [waveFirst]
    have ne : z≠x := fun eq => nx (eq ▸ h0)
    rw [wave,←e,ite_eq_right ne];exact hs.2 z h0

theorem writeChain {l x r : V} {t : List V} (h : W.Chain l x t r)
    (hl : l ∈ W.L) (hr : r ∈ W.L) (nd : (x::t).Nodup) (sub : x::t ⊆ W.L)
    (a b : Int) (left : f l = b) (right : f r = (advance a b (t.length+1)).1)
    (hf : ∀ z ∈ x::t, f z = wave x t a b z) :
    ∀ z ∈ x::t, act W.L W.p f z = 0 := by
  have hx := sub (show x ∈ x::t by simp)
  induction t generalizing x l a b with
  | nil =>
    intro z hz
    have he : z=x := by simpa using hz
    subst z
    change f r = -b at right
    unfold act
    rw [W.edgeFun h hl hr,left,right];omega
  | cons y t ih =>
    have st : y::t ⊆ W.L := fun _ hz => sub (List.mem_cons.mpr (Or.inr hz))
    have hy := st (show y ∈ y::t by simp)
    have ⟨nx,nt⟩ := List.nodup_cons.mp nd
    rw [Chain] at h
    have xval : f x=a := by rw [hf x (by simp),waveFirst]
    have ft : ∀ z ∈ y::t, f z = wave y t (-b) a z := by
      intro z hz
      have ne : z≠x := fun eq => nx (eq ▸ hz)
      rw [hf z (List.mem_cons.mpr (Or.inr hz)),wave,ite_eq_right ne]
    intro z hz
    rcases List.mem_cons.mp hz with he|he
    · subst z; unfold act
      rw [W.edgeFun h.1 hl hy,left,ft y (by simp),waveFirst];omega
    · exact ih h.2 hx nt st (-b) a xval right ft hy z he

end World

namespace Block
variable (b : Block V)
def signal (u v : Int) := wave b.first (b.inner++[b.last]) u v

theorem signalFirst (u v : Int) : b.signal u v b.first=u := waveFirst _ _ _ _

theorem signalLast (nd : b.nodes.Nodup) (u v : Int) :
    b.signal u v b.last = (advance u v b.size).2 := by
  have h := waveLast nd u v
  rw [lastAppend] at h
  exact h

theorem signalOutside {z : V} (n : z ∉ b.nodes) (u v : Int) :
    b.signal u v z = 0 := waveZero n u v

end Block
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.waveFirst
#print axioms BiRamsey.Adaptive.waveLast
#print axioms BiRamsey.Adaptive.waveZero
#print axioms BiRamsey.Adaptive.waveLinear
#print axioms BiRamsey.Adaptive.waveSelf
#print axioms BiRamsey.Adaptive.wavePair
#print axioms BiRamsey.Adaptive.World.readChain
#print axioms BiRamsey.Adaptive.World.writeChain
#print axioms BiRamsey.Adaptive.Block.signalFirst
#print axioms BiRamsey.Adaptive.Block.signalLast
#print axioms BiRamsey.Adaptive.Block.signalOutside
