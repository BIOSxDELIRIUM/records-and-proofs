module
public import Lean
@[expose] public section
namespace FivefoldArithmetic

def T (n m : Int) : Int := 2*(n*n-n+1)-m*(m+1)
def L (n m : Int) : Int := m*m*(m+1)-(n-m)*T n m

theorem mul_mono_nn {a b c d : Int} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d := by
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hab hc)
    (Int.mul_le_mul_of_nonneg_left hcd (Int.le_trans ha hab))

theorem T_nonneg (n m : Int) (hn : 3 ≤ n) (hm : 0 ≤ m) (hmn : m ≤ n) : 0 ≤ T n m := by
  have h := mul_mono_nn hm (show 0 ≤ m+1 by omega) hmn (show m+1 ≤ n+1 by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n-2 by omega)
  have eq : T n m-(n-1)*(n-2)=n*(n+1)-m*(m+1) := by dsimp [T]; grind only []
  omega

theorem criterion_mono (n a m : Int) (hn : 3 ≤ n) (ha : 0 ≤ a)
    (ham : a ≤ m) (hmn : m ≤ n)
    (hbase : 0 < L n a ∧ (n-1)*T n a*T n a < L n a*L n a) :
    0 < L n m ∧ (n-1)*T n m*T n m < L n m*L n m := by
  have hm : 0 ≤ m := Int.le_trans ha ham
  have hTa := T_nonneg n a hn ha (Int.le_trans ham hmn)
  have hTm := T_nonneg n m hn hm hmn
  have hab := mul_mono_nn ha (show 0 ≤ a+1 by omega) ham (show a+1 ≤ m+1 by omega)
  have hT : T n m ≤ T n a := by unfold T; omega
  have hLoss := mul_mono_nn (show 0 ≤ n-m by omega) hTm (show n-m ≤ n-a by omega) hT
  have hsq := mul_mono_nn ha ha ham ham
  have hGain := mul_mono_nn (Int.mul_nonneg ha ha) (show 0 ≤ a+1 by omega) hsq (show a+1 ≤ m+1 by omega)
  have hL : L n a ≤ L n m := by unfold L; omega
  have hLp : 0 < L n m := by omega
  have hL2 := mul_mono_nn (show 0 ≤ L n a by omega) (show 0 ≤ L n a by omega) hL hL
  have hT2 := mul_mono_nn hTm hTm hT hT
  have hhT := Int.mul_le_mul_of_nonneg_left hT2 (show 0 ≤ n-1 by omega)
  refine ⟨hLp, ?_⟩
  have e1 : (n-1)*T n m*T n m = (n-1)*(T n m*T n m) := by grind only []
  have e2 : (n-1)*T n a*T n a = (n-1)*(T n a*T n a) := by grind only []
  omega

def U (n : Int) : Int := n*(n*n+20*n-8)
def W (n : Int) : Int := 23*n*n-44*n+32

theorem base_scaled (n : Int) (hn : 483 ≤ n) :
    0 < U n ∧ 0 ≤ W n ∧ (n-1)*W n*W n < U n*U n := by
  let x := n-483
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hn0 : 0 < n := by omega
  have hnp := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n by omega)
  have hU : 0 < U n := Int.mul_pos hn0 (by omega)
  have hWq := Int.mul_nonneg (show 0 ≤ n-2 by omega) (show 0 ≤ n by omega)
  have eW : W n = 23*((n-2)*n)+2*n+32 := by dsimp [W]; grind only []
  have hW : 0 ≤ W n := by omega
  -- Positive shifted polynomial in Horner form.
  have p5 : 0 ≤ 2409+x := by omega
  have p4 : 0 ≤ 2321337+x*(2409+x) := by have h := Int.mul_nonneg hx p5; omega
  have p3 : 0 ≤ 1118457062+x*(2321337+x*(2409+x)) := by have h := Int.mul_nonneg hx p4; omega
  have p2 : 0 ≤ 269460762783+x*(1118457062+x*(2321337+x*(2409+x))) := by have h := Int.mul_nonneg hx p3; omega
  have p1 : 0 ≤ 25973690632473+x*(269460762783+x*(1118457062+x*(2321337+x*(2409+x)))) := by have h := Int.mul_nonneg hx p2; omega
  have pp : 0 < 1475864378431+x*(25973690632473+x*(269460762783+x*(1118457062+x*(2321337+x*(2409+x))))) := by have h := Int.mul_nonneg hx p1; omega
  have eq : U n*U n-(n-1)*W n*W n =
      1475864378431+x*(25973690632473+x*(269460762783+x*(1118457062+x*(2321337+x*(2409+x))))) := by
    dsimp [U,W,x]
    grind only []
  exact ⟨hU,hW,by omega⟩

theorem quarter_large (n m : Int) (hn : 483 ≤ n) (hm : 3*n ≤ 4*m) (hmn : m ≤ n) :
    0 < L n m ∧ (n-1)*T n m*T n m < L n m*L n m := by
  have hm0 : 0 ≤ m := by omega
  have hT := T_nonneg n m (by omega) hm0 hmn
  obtain ⟨hU,hW,hP⟩ := base_scaled n hn
  have ha := mul_mono_nn (show 0 ≤ 3*n by omega) (show 0 ≤ 3*n+4 by omega) hm (show 3*n+4≤4*m+4 by omega)
  have heT : W n-16*T n m = (4*m)*(4*m+4)-(3*n)*(3*n+4) := by
    dsimp [W,T]
    grind only []
  have ht : 16*T n m ≤ W n := by omega
  have hsq := mul_mono_nn (show 0 ≤ 3*n by omega) (show 0 ≤ 3*n by omega) hm hm
  have hg := mul_mono_nn (Int.mul_nonneg (show 0 ≤ 3*n by omega) (show 0 ≤ 3*n by omega))
    (show 0 ≤ 3*n+4 by omega) hsq (show 3*n+4 ≤ 4*m+4 by omega)
  have hl := mul_mono_nn (show 0 ≤ 4*(n-m) by omega) (show 0 ≤ 16*T n m by omega)
    (show 4*(n-m) ≤ n by omega) ht
  have heL : 64*L n m-4*U n =
      ((4*m)*(4*m)*(4*m+4)-(3*n)*(3*n)*(3*n+4)) +
      (n*W n-(4*(n-m))*(16*T n m)) := by
    dsimp [L,T,U,W]
    grind only []
  have hL : U n ≤ 16*L n m := by omega
  have hLp : 0 < L n m := by omega
  have hL2 := mul_mono_nn (show 0 ≤ U n by omega) (show 0 ≤ U n by omega) hL hL
  have hT2 := mul_mono_nn (show 0 ≤ 16*T n m by omega) (show 0 ≤ 16*T n m by omega) ht ht
  have hhT := Int.mul_le_mul_of_nonneg_left hT2 (show 0 ≤ n-1 by omega)
  have e1 : (n-1)*((16*T n m)*(16*T n m)) = 256*((n-1)*T n m*T n m) := by grind only []
  have e2 : (n-1)*(W n*W n)=(n-1)*W n*W n := by grind only []
  have e3 : (16*L n m)*(16*L n m)=256*(L n m*L n m) := by grind only []
  exact ⟨hLp,by omega⟩

theorem quarter_exact (n m : Int) (hn : 481 ≤ n) (hm : 3*n ≤ 4*m) (hmn : m ≤ n) :
    0 < L n m ∧ (n-1)*T n m*T n m < L n m*L n m := by
  by_cases h : 483 ≤ n
  · exact quarter_large n m h hm hmn
  · have hcases : n=481 ∨ n=482 := by omega
    rcases hcases with hh|hh
    · subst n
      exact criterion_mono 481 361 m (by decide) (by decide) (by omega) hmn (by decide)
    · subst n
      exact criterion_mono 482 362 m (by decide) (by decide) (by omega) hmn (by decide)

theorem twoDeleteMargin (k : Int) (hk : 9 ≤ k) : 0 < 4*k*k-33*k-1 := by
  let x := k-9
  have hx : 0 ≤ x := by dsimp [x]; omega
  have h := Int.mul_nonneg hx (show 0 ≤ 39+4*x by omega)
  have he : 4*k*k-33*k-1=26+x*(39+4*x) := by dsimp [x]; grind only []
  omega

#print axioms quarter_exact
#print axioms twoDeleteMargin
end FivefoldArithmetic
