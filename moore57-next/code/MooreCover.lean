import RamseyC4K3_K4Main
import RamseyC4K3_KmnBase

/-! In a graph of girth at least five and degree k, any m vertices cover
at least m(k+1)-choose(m,2)-floor(m/2) vertices. -/
open Finset LocalCount K4 Km SimpleGraph
namespace MooreBand

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g]

def hits (g : V → V → Prop) [DecidableRel g] (S : Finset V) (z : V) :=
  (S.filter (fun x => g x z)).card

omit [Fintype V] [DecidableEq V] in
lemma incidence (S D : Finset V) (f : V → ℕ) :
    ∑ z ∈ D, hits g S z*f z = ∑ x ∈ S, ∑ z ∈ D, if g x z then f z else 0 := by
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  rw [←sum_filter,sum_const,smul_eq_mul]
  rfl

omit [DecidableEq V] in
lemma moment1 {k : ℕ} (reg : ∀ x, (nb g x).card=k) (S : Finset V) :
    ∑ z, hits g S z = S.card*k := by
  have h := incidence (g:=g) S univ (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have e : ∀ x, ∑ z, (if g x z then 1 else 0 : ℕ) = k := by
    intro x
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    exact reg x
  simp_rw [e,sum_const,smul_eq_mul]

lemma moment2 {k : ℕ} (H : C4Free g) (reg : ∀ x, (nb g x).card=k)
    (tri : ∀ x y z, g x y → g y z → ¬ g z x) (S : Finset V) :
    (∑ z, hits g S z * hits g S z) + (∑ x ∈ S, hits g S x) + S.card ≤
      S.card*(S.card+k) := by
  have bound : ∀ x ∈ S, (∑ z ∈ nb g x, hits g S z) + hits g S x + 1 ≤ S.card+k := by
    intro x hx
    have p : ∀ y ∈ S, ((nb g x).filter (g y)).card +
        (if g y x then 1 else 0) + (if y=x then 1 else 0) ≤
        (1:ℕ)+(if y=x then k else 0) := by
      intro y _
      by_cases eq : y=x
      · subst y
        have e : (nb g x).filter (g x) = nb g x := by ext; simp
        simp [e,H.irr,reg,Nat.add_comm]
      by_cases adj : g y x
      · have e : (nb g x).filter (g y) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro z hz
          rw [mem_filter,mem_nb] at hz
          exact tri y x z adj hz.1 (H.symm _ _ hz.2)
        simp [eq,adj,e]
      have le : ((nb g x).filter (g y)).card ≤ 1 := by
        rw [card_le_one]
        intro z hz w hw
        rw [mem_filter,mem_nb] at hz hw
        exact H.common_uniq eq hz.2 hz.1 hw.2 hw.1
      simpa [eq,adj] using le
    have b := sum_le_sum p
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b
    have h := incidence (g:=g) S (nb g x) (fun _ => 1)
    simp only [mul_one] at h
    have counts : ∀ y, ∑ z ∈ nb g x, (if g y z then 1 else 0 : ℕ) =
        ((nb g x).filter (g y)).card := by
      intro y
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    simp_rw [counts] at h
    rw [h]
    have l : ∑ y ∈ S, (if g y x then 1 else 0 : ℕ) = hits g S x := by
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
      rfl
    rw [l,sum_ite_eq',sum_ite_eq',ite_eq_left hx,ite_eq_left hx] at b
    exact b
  have b := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at b
  have h := incidence (g:=g) S univ (hits g S)
  have j : ∀ x, ∑ z, (if g x z then hits g S z else 0) = ∑ z ∈ nb g x, hits g S z := by
    intro x
    rw [←sum_filter]
    rfl
  simp_rw [j] at h
  rw [h]
  exact b

lemma cover {k : ℕ} (H : C4Free g) (reg : ∀ x, (nb g x).card=k)
    (tri : ∀ x y z, g x y → g y z → ¬ g z x) (S : Finset V) :
    2*(S.card*k) + 2*S.card ≤ S.card*S.card + 2*(cov g S).card := by
  have p : ∀ z : V, 3*hits g S z + (if z ∈ S then 1 else 0) ≤
      hits g S z * hits g S z + (if z ∈ S then hits g S z else 0)
         + 2*(if z ∈ cov g S then 1 else 0) := by
    intro z
    by_cases h : z ∈ S
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (subset_cov _ h)]
      nlinarith [Nat.zero_le (hits g S z)]
    rw [ite_eq_right h,ite_eq_right h]
    by_cases hz : hits g S z = 0
    · simp [hz]
    have hp : z ∈ cov g S := by
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
      exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,mem_cl.mpr (Or.inr (mem_filter.mp hx).2)⟩
    rw [ite_eq_left hp]
    rcases (show hits g S z = 1 ∨ 2 ≤ hits g S z by omega) with h1|h2
    · rw [h1]
    · nlinarith
  have b := sum_le_sum (s:=univ) (fun z _ => p z)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    moment1 reg,←sum_filter,←sum_filter,←sum_filter] at b
  simp only [filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] at b
  nlinarith only [b,moment2 H reg tri S]

theorem not_forces_of_moore {k : ℕ} (h : MooreExists k) (m n : ℕ)
    (hn : 2*(k^2+1)+m*m < 2*n+2*(m*k)+2*m) :
    ¬ Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) (k^2+1) := by
  classical
  obtain ⟨G,reg,tri,c4⟩ := h
  have H : C4Free G.Adj :=
    ⟨fun x y h => h.symm, fun _ => G.irrefl, fun a b c d ac bd e f h i => c4 a b c d ac bd e f h i⟩
  have deg : ∀ x, (nb G.Adj x).card = k := by
    intro x
    rw [card_nb_eq_ncard G x]
    exact reg x
  intro yes
  rcases yes G with h|h
  · rw [contains_C4_iff] at h
    obtain ⟨a,b,c,d,_,ac,_,_,bd,_,e,f,i,j⟩ := h
    exact H.noC4 _ _ _ _ ac bd e f i j
  rw [contains_Kmn_compl_iff] at h
  obtain ⟨T,S,cT,cS,hTS⟩ := h
  have u := cover H deg tri T
  have dis : Disjoint (cov G.Adj T) S := by
    rw [Finset.disjoint_left]
    intro x hx hS
    obtain ⟨v,hv,p⟩ := mem_biUnion.mp hx
    exact (mem_cl.mp p).elim (hTS v hv x hS).1 (hTS v hv x hS).2
  have a := card_le_univ (cov G.Adj T ∪ S)
  rw [card_union_of_disjoint dis,cS,Fintype.card_fin] at a
  rw [cT] at u
  omega

#print axioms not_forces_of_moore
end MooreBand
