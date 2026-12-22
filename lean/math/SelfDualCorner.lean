import math.UnsolvedTargets

/-!
# Disk coordinates at the order-three modular point

The coordinate w=(τ−ρ)/(τ−conj ρ) sends the physical upper half-plane
to the unit disk and ρ=(1+i√3)/2 to zero. In this coordinate the
modular transformation τ ↦ 1−1/τ is exactly multiplication by −ρ.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Set Filter Topology
open scoped ComplexConjugate

def rotate (z : ℂ) := -corner*z
def modular (τ : ℂ) := 1-τ⁻¹
def coord (τ : ℂ) := (τ-corner)/(τ-conj corner)
def point (z : ℂ) := (corner-z*conj corner)/(1-z)

theorem norm_corner : ‖corner‖ = 1 := by
  have h : ‖corner‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [corner]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith [norm_nonneg corner]

theorem in_chamber : chamber corner := by
  refine ⟨?_,?_,?_,norm_corner.ge⟩ <;> norm_num [corner]

theorem corner_sq : corner^2 = corner-1 := by
  apply Complex.ext <;> simp only [corner,pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem conjugate : conj corner = 1-corner := by
  apply Complex.ext <;> norm_num [corner]

theorem distinct : corner ≠ conj corner := by
  intro h
  have t := congrArg Complex.im h
  rw [Complex.conj_im] at t
  linarith [in_chamber.1]

theorem rotation_norm (z : ℂ) : ‖rotate z‖ = ‖z‖ := by
  rw [rotate,norm_mul,norm_neg,norm_corner,one_mul]

theorem cycle (z : ℂ) : rotate (rotate (rotate z)) = z := by
  calc
    _ = -(corner^2)*corner*z := by unfold rotate; ring
    _ = z := by rw [corner_sq]; linear_combination -z * corner_sq

theorem sum_zero (z : ℂ) : z + rotate z + rotate (rotate z) = 0 := by
  unfold rotate
  linear_combination z * corner_sq

theorem difference (τ : ℂ) :
    ‖τ-conj corner‖^2 - ‖τ-corner‖^2 = 4*τ.im*corner.im := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

variable {τ z : ℂ}

theorem upper_iff : 0 < τ.im ↔ ‖τ-corner‖ < ‖τ-conj corner‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  conv_rhs => rw [← sub_pos,difference]
  exact ⟨fun h => mul_pos (mul_pos (by norm_num) h) in_chamber.1,
    fun h => pos_of_mul_pos_right (pos_of_mul_pos_left h in_chamber.1.le) (by norm_num)⟩

theorem denominator (p : 0 < τ.im) : τ - conj corner ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (upper_iff.mp p))

theorem disk (p : 0 < τ.im) : ‖coord τ‖ < 1 := by
  rw [coord,norm_div,div_lt_one (norm_pos_iff.mpr (denominator p))]
  exact upper_iff.mp p

theorem ne_one (p : ‖z‖ < 1) : 1-z ≠ 0 := sub_ne_zero.mpr fun e => by
  rw [← e,norm_one] at p
  exact lt_irrefl _ p

theorem at_center : point 0 = corner := by simp [point]
theorem at_corner : coord corner = 0 := by simp [coord]

theorem recover (p : 0 < τ.im) : point (coord τ) = τ := by
  rw [point,div_eq_iff (ne_one (disk p)),coord]
  have u := denominator p
  field_simp
  ring

theorem parts (p : ‖z‖ < 1) :
    point z - conj corner = (corner-conj corner)/(1-z) ∧
    point z - corner = z*(point z - conj corner) := by
  have u := ne_one p
  unfold point
  constructor <;> field_simp <;> ring

theorem inverse (p : ‖z‖ < 1) : coord (point z) = z := by
  obtain ⟨a,b⟩ := parts p
  rw [coord,b,mul_div_cancel_right₀ _ (a.symm ▸ div_ne_zero
    (sub_ne_zero.mpr distinct) (ne_one p))]

theorem upper (p : ‖z‖ < 1) : 0 < (point z).im := by
  obtain ⟨a,b⟩ := parts p
  apply upper_iff.mpr
  rw [b,norm_mul,a]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr
    (div_ne_zero (sub_ne_zero.mpr distinct) (ne_one p))) p

theorem not_zero (p : 0 < τ.im) : τ ≠ 0 := fun h => by simp [h] at p

theorem rotated (p : ‖z‖ < 1) : point (rotate z) = modular (point z) := by
  have e : ‖rotate z‖ < 1 := by rwa [rotation_norm]
  have n := ne_one e
  have u := ne_one p
  have v := not_zero (upper p)
  rw [modular,eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,inv_eq_one_div,
    div_eq_iff v]
  unfold point
  field_simp
  rw [rotate,conjugate]
  ring_nf
  have cube : corner^3 = -1 := by
    rw [pow_succ,corner_sq]
    linear_combination corner_sq
  simp only [cube,corner_sq]
  ring

theorem coord_continuous (p : 0 < τ.im) : ContinuousAt coord τ := by
  unfold coord
  exact (continuousAt_id.sub continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) (denominator p)

theorem point_continuous (p : ‖z‖ < 1) : ContinuousAt point z := by
  unfold point
  exact (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
    (continuousAt_const.sub continuousAt_id) (ne_one p)

def invariant (S : ℂ → Set ℝ) : Prop := ∀ τ, 0 < τ.im → S (modular τ) = S τ

theorem orbit {S : ℂ → Set ℝ} (h : invariant S) (p : ‖z‖ < 1) :
    S (point (rotate z)) = S (point z) := by rw [rotated p,h _ (upper p)]

end
end Theory.SelfDualCorner
