import math.BellGrid

/-!
# Computable enclosures for the real Grothendieck constant of order three

This is an exhaustive algorithm, intended as a computability proof. It uses
only finite sets, rational arithmetic and comparison. For k grid points,
round each coefficient to a multiple of 1/(Nk²). Test all pairs of sign
vectors allowing slack 1/N, then divide by 1 + 1/N to restore validity.
-/
namespace Theory.BellEnumeration
open GrothendieckThree BellGrid

abbrev Weights (N k : ℕ) := Fin k → Fin k → Code (N*k*k)
abbrev Signs (k : ℕ) := (Fin k → Bool) × (Fin k → Bool)
variable {N k : ℕ}

def sgn (b : Bool) : ℚ := if b then 1 else -1

def pay (N k : ℕ) (W : Weights N k) (X : Fin k → Fin k → ℚ) : ℚ :=
  ∑ i, ∑ j, value (N*k*k) (W i j) * X i j

def candidate (N : ℕ) (W : Weights N (size N)) : ℚ :=
  if ∀ s : Signs (size N),
      pay N _ W (fun i j => sgn (s.1 i) * sgn (s.2 j)) ≤ 1 + 1/(N:ℚ) then
    pay N _ W (gram N) / (1 + 1/(N:ℚ))
  else 1

def estimate (N : ℕ) : ℚ :=
  max 1 (Finset.univ.sup' Finset.univ_nonempty (candidate N))

def mesh (n : ℕ) := 12 * 2^n
def lo (n : ℕ) := 1 / (estimate (mesh n) + 12/(mesh n : ℚ))
def hi (n : ℕ) := 1 / estimate (mesh n)

noncomputable section

def form (N k : ℕ) (W : Weights N k) : Table k k →ₗ[ℝ] ℝ where
  toFun X := ∑ i, ∑ j, (value (N*k*k) (W i j) : ℝ) * X i j
  map_add' X Y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum,mul_left_comm]

theorem cast_sign (W : Weights N k) (s : Signs k) :
    (pay N _ W (fun i j => sgn (s.1 i) * sgn (s.2 j)) : ℝ) = form N k W (vertex s) := by
  have he (b : Bool) : (sgn b : ℝ) = bit b := by cases b <;> norm_num [sgn,bit]
  simp [pay,form,vertex,product,he]

theorem cast_gram (W : Weights N (size N)) :
    (pay N _ W (gram N) : ℝ) = form N _ W (realGram N) := by
  simp [pay,form,realGram]

theorem lower (N : ℕ) : 1 ≤ (estimate N : ℝ) ∧ (estimate N : ℝ) ≤ K := by
  obtain ⟨W,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (candidate N)
  rw [estimate,e,Rat.cast_max,Rat.cast_one]
  refine ⟨le_max_left _ _,max_le K_bounds.1 ?_⟩
  unfold candidate
  split
  · rename_i h
    have hp : 0 < 1 + 1/(N:ℝ) := by positivity
    have hf : Valid ((1 + 1/(N:ℝ))⁻¹ • form N _ W) := by
      intro s
      rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hp,mul_one,← cast_sign]
      have hs := (Rat.cast_le (K := ℝ)).mpr (h s)
      push_cast at hs
      exact hs
    rw [Rat.cast_div,cast_gram,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_one,
      Rat.cast_natCast,div_eq_inv_mul]
    exact grid_le hf
  · simpa using K_bounds.1

def elementary (i j : Fin k) : Table k k :=
  product (fun a => if i = a then 1 else 0) (fun b => if j = b then 1 else 0)

theorem coefficients {F : Table k k →ₗ[ℝ] ℝ} (hf : Valid F) (i j : Fin k) :
    |F (elementary i j)| ≤ 1 := by
  let a := fun s : Fin k => if i = s then (1:ℝ) else 0
  let b := fun s : Fin k => if j = s then (1:ℝ) else 0
  have ha (s) : |a s| ≤ 1 := by simp [a]; split <;> norm_num
  have hb (s) : |b s| ≤ 1 := by simp [b]; split <;> norm_num
  refine abs_le.mpr ⟨?_,box hf a b ha hb⟩
  have e : product (-a) b = -elementary i j := by ext; simp only [product,elementary,a,b,Pi.neg_apply,neg_mul]
  have h := box hf (-a) b (by simpa using ha) hb
  rw [e,map_neg] at h
  linarith

theorem expand (F : Table k k →ₗ[ℝ] ℝ) (X : Table k k) :
    F X = ∑ i, ∑ j, F (elementary i j) * X i j := by
  have e : X = ∑ i, ∑ j, X i j • elementary i j := by
    ext a b
    simp [elementary,product,Finset.sum_apply,mul_ite]
  calc
    F X = F (∑ i, ∑ j, X i j • elementary i j) := congrArg F e
    _ = _ := by simp [map_sum,mul_comm]

theorem rounded (hN : 0 < N) (hk : 0 < k) {F : Table k k →ₗ[ℝ] ℝ} (hf : Valid F) :
    ∃ W : Weights N k, ∀ (X : Table k k) (c : ℝ), (∀ i j, |X i j| ≤ c) →
      |form N k W X - F X| ≤ c / N := by
  choose W _ hw using fun i j => truncate (Nat.mul_pos (Nat.mul_pos hN hk) hk) (coefficients hf i j)
  refine ⟨W,fun X c hc => ?_⟩
  have e (i j : Fin k) :
      |(value (N*k*k) (W i j) : ℝ) * X i j - F (elementary i j) * X i j| ≤
      (1/((N:ℝ)*k*k))*c := by
    rw [← sub_mul,abs_mul,abs_sub_comm]
    apply mul_le_mul _ (hc i j) (abs_nonneg _) (by positivity)
    exact_mod_cast hw i j
  rw [expand F]
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, (1/((N:ℝ)*k*k))*c := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => e i j)
    _ = c / N := by simp; field_simp

theorem vertex_small (s : Signs k) (i j) : |vertex s i j| ≤ 1 := by
  simp only [vertex,product,Function.comp_apply,bit]
  split <;> split <;> norm_num

theorem gram_small (N : ℕ) (i j) : |realGram N i j| ≤ 3 := by
  simp only [realGram,gram,Rat.cast_sum,Rat.cast_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin 3, (1:ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_one₀ (short _ _ _) (abs_nonneg _) (short _ _ _)
    _ = 3 := by norm_num

theorem upper (hN : 0 < N) : K ≤ (estimate N : ℝ) + 12/N := by
  have e : (12:ℝ)/N = 6/N + 6/N := by ring
  rw [e,← add_assoc]
  apply BellGrid.reduce hN
  intro F hf
  obtain ⟨W,hw⟩ := rounded hN (by unfold size; positivity) hf
  have ht (s : Signs (size N)) :
      pay N _ W (fun i j => sgn (s.1 i) * sgn (s.2 j)) ≤ 1 + 1/(N:ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [cast_sign,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    linarith [(abs_le.mp (hw (vertex s) 1 (vertex_small s))).2,hf s]
  have hc : candidate N W ≤ estimate N :=
    le_max_of_le_right (Finset.le_sup' (candidate N) (Finset.mem_univ W))
  have hc' : (candidate N W : ℝ) ≤ (estimate N : ℝ) := by exact_mod_cast hc
  rw [candidate,if_pos ht,Rat.cast_div,cast_gram,Rat.cast_add,Rat.cast_div,Rat.cast_one,
    Rat.cast_natCast,div_le_iff₀ (by positivity)] at hc'
  have h := (abs_le.mp (hw (realGram N) 3 (gram_small N))).1
  have hd := div_le_div_of_nonneg_right ((lower N).2.trans K_bounds.2) (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_add,mul_one,mul_one_div] at hc'
  rw [show (6:ℝ)/N = 3/N + 3/N by ring]
  linarith

theorem enclose (n : ℕ) :
    (lo n : ℝ) ≤ 1/K ∧ 1/K ≤ (hi n : ℝ) ∧ hi n - lo n ≤ (1/2 : ℚ)^n := by
  have hm : 0 < mesh n := by unfold mesh; positivity
  have h := lower (mesh n)
  have he : 0 < (estimate (mesh n) : ℝ) := zero_lt_one.trans_le h.1
  refine ⟨?_,?_,?_⟩
  · unfold lo
    push_cast
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le K_bounds.1) (upper hm)
  · unfold hi
    push_cast
    exact one_div_le_one_div_of_le he h.2
  · let a := estimate (mesh n)
    let d := 12/(mesh n : ℚ)
    have hd : 0 < d := by unfold d; positivity
    have ha : 1 ≤ a := by exact_mod_cast h.1
    have ha' : 0 < a := zero_lt_one.trans_le ha
    have hd' : d = (1/2 : ℚ)^n := by
      simp [d,mesh]
      field_simp
    rw [← hd']
    change 1/a - 1/(a+d) ≤ d
    rw [div_sub_div _ _ ha'.ne' (by positivity : a+d ≠ 0), div_le_iff₀ (by positivity)]
    have hp : 1 ≤ a * (a+d) := one_le_mul_of_one_le_of_one_le ha (by linarith)
    nlinarith

end
end Theory.BellEnumeration
