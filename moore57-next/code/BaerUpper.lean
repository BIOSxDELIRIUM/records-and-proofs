import RamseyC4K3_Sharp
import Mathlib.Tactic.Linarith

/-! The short-interval branch of Harborth and Mengersen (1996, Theorem 3(i)).
A separate elementary proof using the local branch counts of the BIOS Ramsey library. -/
open Finset LocalCount LocalCount.C4Free

namespace Baer

variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]

/-- A pair of small branches forces a lower bound on all the others. -/
lemma budget_pair (H : C4Free g) (v : V) (h m : ℕ) (hd : 2 ≤ (nb g v).card)
    (hm : 2*m ≤ h+1)
    (pair : ∀ a b, g v a → g v b → a ≠ b → h ≤ (Rof g v a).card + (Rof g v b).card) :
    h + m*((nb g v).card-2) + (nb g v).card + 1 ≤ Fintype.card V := by
  have one : ∃ a ∈ nb g v, ∀ b ∈ (nb g v).erase a, m ≤ (Rof g v b).card := by
    by_cases low : ∃ a ∈ nb g v, (Rof g v a).card < m
    · obtain ⟨a,ha,t⟩ := low
      refine ⟨a,ha,?_⟩
      intro b hb
      rw [mem_erase] at hb
      have := pair b a (mem_nb.mp hb.2) (mem_nb.mp ha) hb.1
      omega
    · push Not at low
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb g v).card by omega)
      exact ⟨a,ha,fun b hb => low b (mem_erase.mp hb).2⟩
  obtain ⟨a,ha,good⟩ := one
  have ea := card_erase_add_one ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((nb g v).erase a).card by omega)
  have eb := card_erase_add_one hb
  have p := pair b a (mem_nb.mp (mem_erase.mp hb).2) (mem_nb.mp ha) (mem_erase.mp hb).1
  have ba := H.B_erase v (nb g v) (Finset.Subset.refl _) ha
  have bb := H.B_erase v _ (erase_subset _ _) hb
  have t := le_card_biUnion (Rof g v) m (((nb g v).erase a).erase b)
    (H.Rdisj v _ ((erase_subset _ _).trans (erase_subset _ _)))
    (fun z hz => good z (mem_erase.mp hz).2)
  rw [show (nb g v).card-2 = (((nb g v).erase a).erase b).card by omega]
  have := card_le_card (B_sub (adj := g) v (nb g v))
  have := H.card_RR v
  omega

structure Short (g : V → V → Prop) [DecidableRel g] (k : ℕ) : Prop extends C4Free g where
  big : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 3*k ≤ (U3 g a b c).card + 5
  k4 : 4 ≤ k
  small : Fintype.card V < k*k
  enough : 3 ≤ Fintype.card V

namespace Short
variable {k : ℕ} (H : Short g k)
include H

lemma pair {v a b : V} (ha : g v a) (hb : g v b) (hne : a ≠ b) :
    3*k ≤ (nb g v).card + (Rof g v a).card + (Rof g v b).card + 3 := by
  have := P2 ha hb hne
  have := H.big v a b (H.ne_of_adj ha) (H.ne_of_adj hb) hne
  omega

/-- The borderline k=4 would require a perfect matching on seven vertices. -/
lemma seven (v : V) (hk : k=4) (hd : (nb g v).card=7) : False := by
  subst k
  have hn := H.small
  have lb : ∀ a, g v a → 1 ≤ (Rof g v a).card := by
    intro a ha
    by_contra! h
    have t := H.budget v ((nb g v).erase a) (erase_subset _ _) 2 (by
      intro b hb
      rw [mem_erase,mem_nb] at hb
      have := H.pair hb.2 ha hb.1
      omega)
    rw [card_erase_of_mem (mem_nb.mpr ha)] at t
    omega
  have ub : ∀ a, g v a → (Rof g v a).card ≤ 1 := by
    intro a ha
    have eq := H.B_erase v (nb g v) (Finset.Subset.refl _) (mem_nb.mpr ha)
    have l := le_card_biUnion (Rof g v) 1 ((nb g v).erase a)
      (H.Rdisj v _ (erase_subset _ _)) (fun b hb => lb b (mem_nb.mp (mem_erase.mp hb).2))
    rw [card_erase_of_mem (mem_nb.mpr ha)] at l
    have := card_le_card (B_sub (adj := g) v (nb g v))
    have := H.card_RR v
    omega
  have even := even_card_of_regular g H.symm H.irr (nb g v) 1 rfl (by
    intro a ha
    obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp
      (show 1 < ((nb g v).erase a).card by rw [card_erase_of_mem ha,hd]; decide)
    rw [mem_erase,mem_nb] at hb hc
    rw [mem_nb] at ha
    have e : (nb g v).filter (g a) = Mof g v a := by ext; simp [and_comm]
    rw [e]
    have := H.big a b c hb.1.symm hc.1.symm ne
    have := P3 (adj := g) v a b c
    have := H.Mof_card_le ha
    have := H.Mof_card_le hb.2
    have := H.Mof_card_le hc.2
    have := ub a ha
    have := ub b hb.2
    have := ub c hc.2
    omega)
  omega

lemma max_degree (v : V) : (nb g v).card < k := by
  have hk := H.k4
  have hn := H.small
  by_contra! hd
  by_cases hi : k+3 ≤ (nb g v).card
  · have h := H.budget_triple v (p:=k-2) (m:=3*k-9) (by omega)
      (fun a b c ha hb hc hab hac hbc => by
        have := P3 (adj:=g) v a b c
        have := H.big a b c hab hac hbc
        have := H.Mof_card_le ha
        have := H.Mof_card_le hb
        have := H.Mof_card_le hc
        omega) (by omega) (by omega)
    have h1 : (k-2-1)+3=k := by omega
    have h2 : (nb g v).card-3+3=(nb g v).card := by omega
    have h3 : 3*k-9+9=3*k := by omega
    have h4 := Nat.mul_le_mul_left (k-2-1) (show k ≤ (nb g v).card-3 by omega)
    have hh : k=4 ∧ (nb g v).card=7 := by
      have : k+((nb g v).card) < 12 := by
        nlinarith only [h,hn,h1,h2,h3,h4]
      omega
    exact H.seven v hh.1 hh.2
  rcases (show (nb g v).card=k ∨ (nb g v).card=k+1 ∨ (nb g v).card=k+2 by omega) with e|e|e
  · have c := budget_pair H.toC4Free v (2*k-3) (k-1) (by omega) (by omega)
      (fun a b ha hb ne => by have := H.pair ha hb ne; omega)
    rw [e] at c
    nlinarith only [c,hn,show 2*k-3+3=2*k by omega,show k-1+1=k by omega,show k-2+2=k by omega]
  · have c := budget_pair H.toC4Free v (2*k-4) (k-2) (by omega) (by omega)
      (fun a b ha hb ne => by have := H.pair ha hb ne; omega)
    rw [e] at c
    nlinarith only [c,hn,show 2*k-4+4=2*k by omega,show k-2+2=k by omega,
      show k+1-2+1=k by omega]
  · have c := budget_pair H.toC4Free v (2*k-5) (k-2) (by omega) (by omega)
      (fun a b ha hb ne => by have := H.pair ha hb ne; omega)
    rw [e,Nat.add_sub_cancel] at c
    nlinarith only [c,hn,hk,show 2*k-5+5=2*k by omega,show k-2+2=k by omega]

lemma impossible : False := by
  have h : ∀ v, (nb g v).card ≤ 1 := by
    intro v
    by_contra! hd
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hd
    rw [mem_nb] at hx hy
    have := H.pair hx hy ne
    have := H.r_succ_le hx
    have := H.r_succ_le hy
    have := H.max_degree v
    have := H.max_degree x
    have := H.max_degree y
    omega
  obtain ⟨a,_,b,_,c,_,hab,hac,hbc⟩ := two_lt_card.mp
    (show 2 < (univ : Finset V).card by rw [card_univ]; exact H.enough)
  have e : U3 g a b c ⊆ nb g a ∪ nb g b ∪ nb g c := by
    intro u hu
    simp only [mem_union,mem_nb]
    exact or_assoc.mpr (mem_U3.mp hu).2.2.2
  have := H.big a b c hab hac hbc
  have := card_le_card e
  have := card_union_le (nb g a ∪ nb g b) (nb g c)
  have := card_union_le (nb g a) (nb g b)
  have := h a
  have := h b
  have := h c
  have := H.k4
  omega

end Short

theorem short_upper (N n k : ℕ) (hk : 4 ≤ k) (hs : N < k*k)
    (hn : n+3*k=N+3) : Arrows N n := by
  classical
  intro adj symm irr
  by_contra! h
  have h' : ¬ (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b ∧ adj b c ∧ adj c d ∧ adj d a) ∧
    ¬ (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin N), S.card = n ∧
      ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬adj a x ∧ ¬adj b x ∧ ¬adj c x) := by
      push Not
      exact h
  refine Short.impossible (k:=k) (g:=adj)
    ⟨c4Free_of_noC4 symm irr h'.1,?_,hk,by rwa [Fintype.card_fin],by rw [Fintype.card_fin]; omega⟩
  intro a b c hab hac hbc
  have t := bigU_of_noK3 h'.2 hab hac hbc
  rw [Fintype.card_fin] at t
  omega

#print axioms short_upper
end Baer
