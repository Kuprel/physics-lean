import math.WallProjection

/-!
# Adding weak wall detectors before prediction

For a finite family of detectors, the sum of squared overlaps divided
by an upper bound for the Gram matrix is an achievable prediction
score. We prove two simple sufficient bounds. If the overlaps have
been oriented positively, only the positive part of each Gram row
has to be summed.
-/
namespace Theory.WallFamily
noncomputable section
set_option autoImplicit false
open MeasureTheory WilsonPairing WilsonResampling WallProjection Finset

variable {ι : Type*} [Fintype ι] {C : ℝ}

theorem row (c : ι → ℝ) (G P : ι → ι → ℝ) (s : ∀ i j, P i j = P j i)
    (b : ∀ i, ∑ j, P i j ≤ C)
    (e : ∀ i j, 2 * (c i * (c j * G i j)) ≤ c i^2 * P i j + c j^2 * P i j) :
    ∑ i, ∑ j, c i * (c j * G i j) ≤ C * ∑ i, c i^2 := by
  have a := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => e i j
  simp only [← mul_sum,sum_add_distrib] at a
  have v : (∑ i, ∑ j, c j^2*P i j) = ∑ i, c i^2*(∑ j, P i j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [s i j]
  rw [v] at a
  have q : (∑ i, c i^2*(∑ j, P i j)) ≤ C*∑ i, c i^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (b i) (sq_nonneg _)
  simp only [← mul_sum]
  linarith

theorem abs_row (c : ι → ℝ) (G : ι → ι → ℝ) (s : ∀ i j, G i j = G j i)
    (b : ∀ i, ∑ j, |G i j| ≤ C) :
    ∑ i, ∑ j, c i * (c j * G i j) ≤ C * ∑ i, c i^2 := by
  refine row c G (fun i j => |G i j|) (fun i j => congrArg abs (s i j)) b ?_
  intro i j
  have h := le_abs_self (c i * (c j * G i j))
  rw [abs_mul,abs_mul] at h
  have a := mul_nonneg (sq_nonneg (|c i| - |c j|)) (abs_nonneg (G i j))
  rw [sub_sq,sq_abs,sq_abs] at a
  linarith only [a,h]

theorem pos_row (c : ι → ℝ) (G : ι → ι → ℝ) (s : ∀ i j, G i j = G j i)
    (b : ∀ i, ∑ j, max (G i j) 0 ≤ C) (a : ∀ i, 0 ≤ c i) :
    ∑ i, ∑ j, c i * (c j * G i j) ≤ C * ∑ i, c i^2 := by
  refine row c G (fun i j => max (G i j) 0) (fun i j => by rw [s i j]) b ?_
  intro i j
  have h := mul_le_mul_of_nonneg_left (le_max_left (G i j) 0) (mul_nonneg (a i) (a j))
  have y := mul_nonneg (sq_nonneg (c i - c j)) (le_max_right (G i j) 0)
  linarith only [y,h]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

def combine (c : ι → ℝ) (A : ι → C(X,ℂ)) := ∑ i, c i • A i

theorem response (c : ι → ℝ) (A : ι → C(X,ℂ)) (f : C(X,ℂ)) :
    moment μ f (combine c A) = ∑ i, c i * moment μ f (A i) := by
  have j : ∀ a : C(X,ℂ), Integrable (fun x => f x * star (a x)) μ := by
    intro a
    simpa only [ContinuousMap.id_apply,mul_comm] using prod_int μ (ContinuousMap.id _) a f
  have e : moment μ f (combine c A) = ∑ i, moment μ f (c i • A i) := by
    simp only [moment,combine,ContinuousMap.sum_apply,star_sum,mul_sum,
      integral_finsetSum _ (fun i _ => j (c i • A i)),Complex.re_sum]
  rw [e]
  exact sum_congr rfl fun i _ => by rw [pairing,pairing,scale_left]

theorem covariance (c : ι → ℝ) (A : ι → C(X,ℂ)) :
    moment μ (combine c A) (combine c A) =
      ∑ i, ∑ j, c i * (c j * moment μ (A i) (A j)) := by
  rw [response]
  exact sum_congr rfl fun i _ => by rw [symmetry,response,mul_sum]

theorem scaled (P f : C(X,ℂ)) (p : 0 < C) :
    C * score μ f (C⁻¹ • P) =
      2*moment μ f P - moment μ P P / C := by
  rw [score,pairing,pairing,pairing,pairing]
  simp only [scale_left,scale_right]
  field_simp

/-- Using approximate overlaps as coefficients costs only their squared
error. The Gram estimate need hold only in this one direction. -/
theorem observed (A : ι → C(X,ℂ)) (f : C(X,ℂ)) (c : ι → ℝ) (p : 0 < C)
    (b : ∑ i, ∑ j, c i * (c j * moment μ (A i) (A j)) ≤ C*∑ i, c i^2) :
    ∑ i, ((moment μ f (A i))^2 - (moment μ f (A i)-c i)^2) ≤
      C * score μ f (C⁻¹ • combine c A) := by
  rw [scaled μ _ _ p,response,covariance]
  have e : ∑ i, ((moment μ f (A i))^2 - (moment μ f (A i)-c i)^2) =
      2*(∑ i, c i*moment μ f (A i)) - ∑ i, c i^2 := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  apply sub_le_sub_left
  rw [div_le_iff₀ p,mul_comm (∑ i, c i^2)]
  exact b

theorem oriented (A : ι → C(X,ℂ)) (f : C(X,ℂ)) (c : ι → ℝ) (p : 0 < C)
    (b : ∀ i, ∑ j, max (moment μ (A i) (A j)) 0 ≤ C)
    (a : ∀ i, 0 ≤ c i) (e : ∀ i, c i ≤ moment μ f (A i)) :
    ∑ i, c i^2 ≤ C * score μ f (C⁻¹ • combine c A) := by
  have v := pos_row c _ (fun i j => symmetry (μ := μ) (A i) (A j)) b a
  apply le_trans _ (observed μ A f c p v)
  exact sum_le_sum fun i _ => by nlinarith only [mul_le_mul_of_nonneg_left (e i) (a i)]

theorem exact_overlaps (A : ι → C(X,ℂ)) (f : C(X,ℂ)) (p : 0 < C)
    (b : ∀ i, ∑ j, |moment μ (A i) (A j)| ≤ C) :
    ∑ i, (moment μ f (A i))^2 ≤
      C * score μ f (C⁻¹ • combine (fun i => moment μ f (A i)) A) := by
  have v := abs_row (fun i => moment μ f (A i)) _ (fun i j => symmetry (μ := μ) (A i) (A j)) b
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero] using
    observed μ A f _ p v


end
end Theory.WallFamily
