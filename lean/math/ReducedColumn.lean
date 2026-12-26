import math.EntropyMixing

/-!
# Removing a column of bipartite amplitudes

We keep the squared norm explicit. This avoids a singular estimate at
zero when comparing the normalized entropies before and after deletion.
-/
namespace Theory.ReducedColumn
open Matrix Real Shannon EntropySplitting EntropyMixing TraceDistance
open Universal Composite MeasureTheory
open scoped ComplexOrder
noncomputable section

variable {M I : Type} [Fintype M] [Fintype I]
local notation "Samples" => I → M → ℂ
local notation "m" => (Fintype.card M : ℝ)
local notation "n" => (Fintype.card I : ℝ)

def weight (v : M → ℂ) := ∑ a, ‖v a‖^2
def total (x : Samples) := ∑ j, weight (x j)
def gram (x : Samples) := ∑ j, ketbra (x j) (x j)

theorem positive (x : Samples) : (gram x).PosSemidef :=
  posSemidef_sum _ fun _ _ => ketbra_posSemidef _

theorem tr (x : Samples) : (gram x).trace = (total x : ℂ) := by
  rw [gram,trace_sum]
  simp [total,weight,trace,ketbra_apply,Complex.mul_conj',
    Complex.ofReal_sum]

omit [Fintype I] in
theorem nonneg (x : M → ℂ) : 0 ≤ weight x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_nonneg' (x : Samples) : 0 ≤ total x := Finset.sum_nonneg fun _ _ => nonneg _

variable [DecidableEq M]

/-- The entropy of the normalized reduction, extended by zero at the
zero vector. -/
def entropy (x : Samples) :=
  (vonNeumann 1 (gram x) - negMulLog (total x)) / total x

def vector (x : Samples) (p : M × I) := ((√(total x) : ℂ)⁻¹) * x p.2 p.1

omit [DecidableEq M] in
theorem reduced (x : Samples) :
    ptraceB (ketbra (vector x) (vector x)) = (total x)⁻¹ • gram x := by
  ext a b
  have sq : ((√(total x) : ℂ))^2 = (total x : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (norm_nonneg' x)
  simp only [ptraceB_apply,ketbra_apply,vector,star_mul',star_inv₀,Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_apply,Complex.real_smul,gram,Matrix.sum_apply,Finset.mul_sum,
    Complex.ofReal_inv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sq,← inv_pow]
  ring

theorem value (x : Samples) :
    entropy x = vonNeumann 1 (ptraceB (ketbra (vector x) (vector x))) := by
  rw [reduced]
  rcases (norm_nonneg' x).eq_or_lt with h|h
  · have e := entropy_read_eigen (PosSemidef.zero : (0 : Matrix M M ℂ).PosSemidef)
    rw [← h,_root_.inv_zero,zero_smul,← e]
    simp [entropy,← h,readIn,entropy_sum]
  have normed : ((total x)⁻¹ • gram x).trace = 1 := by
    rw [trace_smul,tr,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast h.ne')]
  have e := entropy_smul ((positive x).smul (inv_nonneg.mpr h.le)) normed h.le
  rw [smul_inv_smul₀ h.ne'] at e
  rw [entropy,e]
  field_simp
  ring

theorem scale (x : Samples) :
    total x * entropy x = vonNeumann 1 (gram x) - negMulLog (total x) := by
  rcases (norm_nonneg' x).eq_or_lt with h|h
  · have h₀ := (positive x).trace_eq_zero_iff.mp (by rw [tr,← h]; simp)
    rw [← entropy_read_eigen (positive x),← h]
    simp [readIn,h₀,entropy_sum]
  exact mul_div_cancel₀ _ h.ne'

theorem range [Nonempty M] (x : Samples) : 0 ≤ entropy x ∧ entropy x ≤ log m := by
  rcases (norm_nonneg' x).eq_or_lt with h|h
  · simp [entropy,← h,Real.log_nonneg (show 1 ≤ m by exact_mod_cast Fintype.card_pos)]
  rw [value,reduced]
  apply EntropyContinuity.entropy_range ((positive x).smul (inv_nonneg.mpr h.le))
  rw [trace_smul,tr,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast h.ne')]

theorem measurable_entropy : Measurable (entropy (I := I) (M := M)) := by
  have upper : UpperSemicontinuous (fun x : Samples => vonNeumann 1 (gram x)) := by
    intro x b hb
    let U := (positive x).isHermitian.eigenvectorUnitary
    have c : Continuous (fun y : Samples => shannon 1 (readIn U (gram y))) := by
      simp only [entropy_sum]
      apply continuous_finsetSum
      intro i _
      apply continuous_negMulLog.comp
      simp only [readIn,Matrix.mul_apply,gram,Matrix.sum_apply,ketbra_apply]
      fun_prop
    have c₀ : shannon 1 (readIn U (gram x)) < b := by rw [entropy_read_eigen (positive x)]; exact hb
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds c₀)] with y hy
    exact (vonNeumann_le_diag_basis _ zero_lt_one (positive y) U).trans_lt hy
  have ht : Continuous (total (I := I) (M := M)) := by unfold total weight; fun_prop
  exact (upper.measurable.sub (continuous_negMulLog.comp ht).measurable).div ht.measurable

private theorem flag {r s t d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : r+s = t) (ht : 0 < t) (hd : 0 < d) :
    negMulLog r + negMulLog s - negMulLog t ≤ r * log d + t/d := by
  let p := r/t
  let q := s/t
  have hp : 0 ≤ p := div_nonneg hr ht.le
  have hq : 0 ≤ q := div_nonneg hs ht.le
  have pq : p + q = 1 := by unfold p q; rw [← add_div,he,div_self ht.ne']
  have u := negMulLog_le_one_sub_self (mul_nonneg hd.le hp)
  rw [negMulLog_mul,show negMulLog d = -d * log d by rfl] at u
  have h : negMulLog p + negMulLog q ≤ p * log d + 1/d := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add d _ (1/d),mul_one_div_cancel hd.ne']
    linarith only [u,mul_le_mul_of_nonneg_left (negMulLog_le_one_sub_self hq) hd.le,
      congrArg (fun z => d*z) pq]
  have a : t*p = r := mul_div_cancel₀ _ ht.ne'
  have b : t*q = s := mul_div_cancel₀ _ ht.ne'
  conv_lhs => rw [← a,← b,negMulLog_mul,negMulLog_mul]
  conv_rhs => rw [← a]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h ht.le,congrArg (fun z => z * negMulLog t) pq]

variable [DecidableEq I] [Nonempty M] [Nonempty I]

def erase (i : I) (x : Samples) : Samples := fun j => if j = i then 0 else x j

omit [DecidableEq M] [Nonempty M] [Nonempty I] in
theorem parts (i : I) (x : Samples) :
    gram x = gram (erase i x) + ketbra (x i) (x i) ∧
    total x = total (erase i x) + weight (x i) := by
  constructor
  · unfold gram
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun j => ketbra (erase i x j) (erase i x j)) (Finset.mem_univ i)]
    have z : ketbra (0 : M → ℂ) 0 = 0 := by ext; simp [ketbra_apply]
    simp only [erase,ite_true,z,add_zero]
    exact congrArg (· + ketbra (x i) (x i)) (Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_right (Finset.mem_erase.mp hj).1])
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => weight (erase i x j)) (Finset.mem_univ i)]
  have z : weight (0 : M → ℂ) = 0 := by simp [weight]
  simp only [erase,ite_true,z,add_zero]
  exact congrArg (· + weight (x i)) (Finset.sum_congr rfl fun j hj => by
    rw [ite_eq_right (Finset.mem_erase.mp hj).1])

/-- A column of squared norm r changes the entropy by at most
(r/W) log(m n) + 1/n, with W the total squared norm. -/
theorem one_column (x : Samples) (i : I) :
    total x * |entropy x - entropy (erase i x)| ≤
      weight (x i) * (log m + log n) + total x / n := by
  let y := erase i x
  let R := ketbra (x i) (x i)
  have hR : R.PosSemidef := ketbra_posSemidef _
  have r : R.trace.re = weight (x i) := by
    simp [R,trace,ketbra_apply,weight,Complex.re_sum,Complex.mul_conj',← Complex.ofReal_pow]
  have ht := norm_nonneg' x
  have hn : 1 ≤ n := by exact_mod_cast Fintype.card_pos
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hw := nonneg (x i)
  rcases ht.eq_or_lt with z|ht
  · rw [← z,zero_mul,zero_div,add_zero]
    exact mul_nonneg hw (add_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (log_nonneg hn))
  have split := (parts i x).2
  have cx : total x * entropy y = vonNeumann 1 (gram y) - negMulLog (total y) +
      weight (x i) * entropy y := by rw [split,add_mul,scale]
  have a := entropy_sum_le (positive y) hR
  have b := le_entropy_sum (positive y) hR
  have hg : gram x = gram y + R := (parts i x).1
  rw [← hg] at a b
  rw [tr,Complex.ofReal_re,r,← show total x = total y + weight (x i) from split] at b
  have sp : ∑ j, readIn hR.isHermitian.eigenvectorUnitary R j = weight (x i) :=
    (read_sum _ _).trans r
  have u := mass_le_entropy (read_nonneg hR _) sp
  have v := entropy_mass_le (read_nonneg hR _) sp
  rw [entropy_read_eigen hR] at u v
  have bd := flag hw (norm_nonneg' y) ((add_comm _ _).trans split.symm) ht hn'
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht,mul_sub,scale x,cx]
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [b,u,mul_le_mul_of_nonneg_left (range y).2 hw,
      mul_nonneg hw (log_nonneg hn),div_nonneg ht.le hn'.le]
  linarith only [a,v,bd,mul_nonneg hw (range y).1]

/-- Use any reference norm squared A. The two terms on the right will
be controlled by a fourth moment and a variance, respectively. -/
theorem all_columns (x : Samples) (A : ℝ) :
    A^2 * ∑ i, (entropy x - entropy (erase i x))^2 ≤
      8 * (1 + log m + log n)^2 * ((∑ i, weight (x i)^2) + (total x - A)^2) := by
  let W := total x
  let C := log m + log n
  let S := ∑ i, (entropy x - entropy (erase i x))^2
  let Q := ∑ i, weight (x i)^2
  have hW : 0 ≤ W := norm_nonneg' _
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  have hC : 0 ≤ C := add_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos))
    (log_nonneg (by exact_mod_cast Fintype.card_pos))
  have q : Q ≤ W^2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => nonneg _
  have w : W^2 ≤ n * Q := by
    simpa [W,total,Q] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ))
      (fun i => weight (x i))
  have per (i) : W^2 * (entropy x - entropy (erase i x))^2 ≤
      2 * C^2 * weight (x i)^2 + 2 * (W/n)^2 := by
    have h : W * |entropy x - entropy (erase i x)| ≤ weight (x i) * C + W/n := one_column x i
    have d := pow_le_pow_left₀ (mul_nonneg hW (abs_nonneg _)) h 2
    rw [mul_pow,sq_abs] at d
    linarith only [d,sq_nonneg (weight (x i) * C - W/n)]
  have est : W^2 * S ≤ 4 * (1+C)^2 * Q := by
    have z := Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at z
    have t : n * (2 * (W/n)^2) ≤ 2 * Q := by
      field_simp
      linarith only [w]
    change W^2 * S ≤ 2 * C^2 * Q + n * (2 * (W/n)^2) at z
    linarith only [z,t,hQ,mul_nonneg hC hQ,mul_nonneg (sq_nonneg C) hQ]
  have uniform : S ≤ 4 * (1+C)^2 := by
    rcases hW.eq_or_lt with z|z
    · have e (i : I) : total (erase i x) = 0 := by
        change 0 = total x at z
        linarith only [z,(parts i x).2,nonneg (x i),norm_nonneg' (erase i x)]
      change 0 = total x at z
      simp [S,entropy,← z,e]; positivity
    apply le_of_mul_le_mul_left _ (pow_pos z 2)
    rw [mul_comm (W^2) (4*_)]
    exact est.trans (mul_le_mul_of_nonneg_left q (by positivity))
  rw [add_assoc]
  change A^2 * S ≤ 8 * (1+C)^2 * (Q + (W-A)^2)
  linarith only [est,mul_le_mul_of_nonneg_left uniform (sq_nonneg (W-A)),
    mul_nonneg hS (sq_nonneg (2*W-A))]

end
end Theory.ReducedColumn
