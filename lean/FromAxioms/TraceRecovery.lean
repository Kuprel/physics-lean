import FromAxioms.PageMoments

/-!
# Entropy recovery for the signed polynomial form of the trace moments

Write P(a,k) = choose(k+a,a). The normalized signed count involves
P(m-j,k) P(n-j,k) / P(mn,k), multiplied by falling binomials in k.
Each new linear factor is paired with a denominator before applying the
entropy recovery rule. The proof uses integer moments throughout.
-/
namespace FromAxioms.TraceRecovery
open Finset MomentEntropy
noncomputable section

def P (a k : ℕ) : ℝ := (k+a).choose a
def H (a : ℕ) := ∑ i ∈ Ico 1 (a+1), 1 / (i:ℝ)

@[simp] theorem P_zero (a : ℕ) : P a 0 = 1 := by simp [P]
@[simp] theorem zero_P (k : ℕ) : P 0 k = 1 := by simp [P]
theorem P_pos (a k : ℕ) : 0 < P a k := by
  unfold P
  exact_mod_cast (Nat.choose_pos (show a ≤ k+a by omega))
theorem P_step (a k : ℕ) :
    P (a+1) k = P a k * (k + (a:ℝ) + 1) / (a+1) := by
  rw [eq_div_iff (by positivity),mul_comm (P a k)]
  unfold P
  exact_mod_cast (Nat.add_one_mul_choose_eq (k+a) a).symm
theorem H_step (a : ℕ) : H (a+1) = H a + 1 / (a+1:ℝ) := by
  rw [H,H,sum_Ico_succ_top (by omega)]
  push_cast
  rfl

theorem quotient (b d : ℕ) (h : b ≤ d) :
    Recovers (fun k => P b k / P d k) (H d - H b) := by
  induction d, h using Nat.le_induction with
  | base =>
    simpa [div_self (P_pos _ _).ne'] using constant 1
  | succ d _ ih =>
    have r := (ih.div (show (1:ℝ) ≤ d+1 by simp)).scale (d+1)
    convert r using 1
    · funext k
      rw [P_step,add_assoc (k:ℝ)]
      field_simp
    · simp only [H_step, P_zero,div_one]
      field_simp
      ring

def base (a b d k : ℕ) := P a k * P b k / P d k

@[simp] theorem base_zero (a b d : ℕ) : base a b d 0 = 1 := by simp [base]

theorem ratio (a b d : ℕ) (h : a+b ≤ d) :
    Recovers (base a b d) (H d - H b - H a) := by
  induction a generalizing d with
  | zero =>
    have h0 : H 0 = 0 := by simp [H]
    unfold base
    simpa [h0] using quotient b d (by omega)
  | succ a ih =>
    obtain _|d := d
    · omega
    have r := ((ih d (by omega)).ratio (show (1:ℝ) ≤ d+1 by simp) (a+1)).scale
      (((d:ℝ)+1)/(a+1))
    convert r using 1
    · funext k
      simp only [base,P_step, add_assoc]
      field_simp
    · simp only [H_step, base_zero]
      field_simp
      ring

def signed (a b d j k : ℕ) := (-1:ℝ)^j * (k.choose j : ℝ) * base a b d k

theorem binomial (k j : ℕ) :
    (k.choose (j+1):ℝ) = (k.choose j:ℝ) * (k-j:ℝ) / (j+1) := by
  by_cases h : j ≤ k
  · rw [eq_div_iff (by positivity),← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq k j
  · simp [Nat.choose_eq_zero_of_lt (show k < j+1 by omega),
      Nat.choose_eq_zero_of_lt (show k < j by omega)]

theorem signed_step (a b d j k : ℕ) :
    signed a b (d+1) (j+1) k = -(((d:ℝ)+1)/(j+1)) *
      (signed a b d j k * ((k + (-(j:ℝ))) / (k+(d+1:ℝ)))) := by
  simp only [signed,binomial,base,P_step,pow_succ,add_assoc]
  field_simp
  ring

theorem positive_index (a b d j : ℕ) (h : a+b+(j+1) ≤ d) :
    Recovers (signed a b d (j+1)) (1 / (j+1:ℝ)) := by
  induction j generalizing d with
  | zero =>
    obtain _|d := d
    · omega
    have r := ((ratio a b d (by omega)).ratio (show (1:ℝ) ≤ d+1 by simp) 0).scale (-(d+1))
    convert r using 1
    · funext k
      rw [signed_step]
      simp [signed]
    · simp only [Nat.cast_zero, base_zero]
      field_simp
      ring
  | succ j ih =>
    obtain _|d := d
    · omega
    have r := ((ih d (by omega)).ratio (show (1:ℝ) ≤ d+1 by simp) (-((j+1:ℕ):ℝ))).scale
      (-(((d:ℝ)+1)/(((j+1:ℕ):ℝ)+1)))
    convert r using 1
    · exact funext (signed_step a b d (j+1))
    · simp only [signed, Nat.choose_zero_succ]
      push_cast
      field_simp
      ring

def contribution (m n j k : ℕ) :=
  (1 + j/(m*n:ℝ)) * signed (m-j) (n-j) (m*n) j k - (j:ℝ)*(j+1)/(m*n:ℝ) *
    signed (m-j) (n-j) (m*n) (j+1) k

theorem contribution_eq (m n j k : ℕ) :
    contribution m n j k = (-1:ℝ)^j * (k.choose j : ℝ) *
      base (m-j) (n-j) (m*n) k * (1 + (j:ℝ)*(k+1-j:ℝ) / (m*n:ℝ)) := by
  simp only [contribution,signed,binomial,pow_succ]
  have nz : (j:ℝ)+1 ≠ 0 := by positivity
  simp only [div_eq_mul_inv]
  linear_combination ((-1:ℝ)^j * (k.choose j : ℝ) * base (m-j) (n-j) (m*n) k *
    j * (k-j:ℝ) * ((m:ℝ)*n)⁻¹) * (mul_inv_cancel₀ nz)

def sequence (m n k : ℕ) := ∑ j ∈ range (m+1), contribution m n j k

theorem remaining (m n j : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) (hj : j < m) :
    Recovers (contribution m n (j+1)) (1 / (j+1:ℝ) - j / (m*n:ℝ)) := by
  have bound : m+n ≤ m*n := by nlinarith
  have r := positive_index (m-(j+1)) (n-(j+1)) (m*n) j (by omega)
  have s := positive_index (m-(j+1)) (n-(j+1)) (m*n) (j+1) (by omega)
  convert (r.scale (1+((j+1:ℕ):ℝ)/(m*n:ℝ))).add (s.scale (-(((j+1:ℕ):ℝ)*(((j+1:ℕ):ℝ)+1)/(m*n:ℝ)))) using 1
  · funext k
    simp [contribution,sub_eq_add_neg]
  · push_cast
    have mp : 0 < m := by omega
    have np : 0 < n := by omega
    field_simp
    ring

theorem first (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    Recovers (contribution m n 0) (H (m*n) - H n - H m) := by
  have e : contribution m n 0 = base m n (m*n) := by
    funext k; simp [contribution,signed]
  rw [e]
  exact ratio _ _ _ (by nlinarith)

theorem harmonic (m : ℕ) : (∑ j ∈ range m, 1/(j+1:ℝ)) = H m := by
  induction m with
  | zero => simp [H]
  | succ m ih => rw [sum_range_succ,ih,H_step]

theorem arithmetic (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    (∑ j ∈ range m, (j:ℝ)/(m*n:ℝ)) = ((m:ℝ)-1)/(2*n) := by
  rw [← sum_div,← Nat.cast_sum]
  have h : ((∑ j ∈ range m, j):ℕ) * (2:ℝ) = (m:ℝ)*(m-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ m by omega)]
    exact_mod_cast sum_range_id_mul_two m
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  field_simp
  linear_combination h

theorem recovery (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    Recovers (sequence m n) (PageMoments.page m n) := by
  have tail := Recovers.sum (range m) (v := fun j => contribution m n (j+1))
    (w := fun j => 1 / (j+1:ℝ) - j / (m*n:ℝ))
    (fun j hj => remaining m n j hm hn (mem_range.mp hj))
  convert tail.add (first m n hm hn) using 1
  · funext k
    exact sum_range_succ' _ _
  · rw [sum_sub_distrib,harmonic,arithmetic m n hm hn,PageMoments.page]
    have h : H (m*n) = H n + ∑ j ∈ Ico (n+1) (m*n+1), 1 / (j:ℝ) :=
      (sum_Ico_consecutive _ (by omega : 1 ≤ n+1) (by nlinarith : n+1 ≤ m*n+1)).symm
    rw [h]
    ring

end
end FromAxioms.TraceRecovery
