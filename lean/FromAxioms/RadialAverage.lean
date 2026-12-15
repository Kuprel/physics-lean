import FromAxioms.LightPlane
import FromAxioms.ComplexSchur

/-!
# A nonzero radial average of the null translations

A small radial bump averages the shears to a bounded operator. It
commutes with the whole light-ray stabilizer, so irreducibility makes
it scalar. Strong continuity near zero keeps this scalar nonzero.
-/

namespace FromAxioms.RadialAverage
open MeasureTheory Filter Topology SpinLittle ContinuousSpin LightPlane
open LittleCyclic UnitarySchur
noncomputable section

def rotate (z : Circle) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun u := u * (z:ℂ)
  invFun u := u * (↑z:ℂ)⁻¹
  left_inv u := mul_inv_cancel_right₀ (Circle.coe_ne_zero _) _
  right_inv u := inv_mul_cancel_right₀ (Circle.coe_ne_zero _) _
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _
  norm_map' u := by change ‖u * (z:ℂ)‖ = ‖u‖; rw [norm_mul,Circle.norm_coe,mul_one]

abbrev K := C(ℂ,ℝ)

def bump (r : ℝ) : K := ⟨fun u => max (r-‖u‖) 0,by fun_prop⟩

theorem compact (r : ℝ) : HasCompactSupport (⇑(bump r)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r)
  intro x hx
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact max_eq_right (sub_nonpos.mpr hx.le)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Unitary ↥Light H} (strong : ∀ x, Continuous fun A => V A x)

abbrev S (V : Unitary ↥Light H) (u : ℂ) := op V (shear u)

theorem S_zero : S V 0 = 1 := by
  ext x
  change V (shear 0) x = x
  rw [shear_zero,map_one]
  rfl

theorem S_add (a b : ℂ) : S V (a+b) = S V a * S V b := by
  ext x
  change V (shear (a+b)) x = _
  rw [shear_add,map_mul]
  rfl

def avg (V : Unitary ↥Light H) (f : K) (x : H) := ∫ u, f u • V (shear u) x

include strong in
theorem integrable {f : K} (hf : HasCompactSupport (⇑f)) (x : H) :
    Integrable (fun u => f u • V (shear u) x) volume :=
  (f.continuous.smul ((strong x).comp shear_cont)).integrable_of_hasCompactSupport
    (hf.smul_right (f' := fun u => V (shear u) x))

theorem bound (f : K) (x : H) :
    ‖avg V f x‖ ≤ (∫ u, ‖f u‖) * ‖x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_smul,LinearIsometryEquiv.norm_map,integral_mul_const]

def average {f : K} (hf : HasCompactSupport (⇑f)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := avg V f
      map_add' x y := by
        simp only [avg,map_add,smul_add]
        exact integral_add (integrable strong hf x) (integrable strong hf y)
      map_smul' c x := by
        simp only [avg,map_smul,RingHom.id_apply,smul_comm _ c]
        exact integral_smul c _ }
    _ (bound f)

variable [CompleteSpace H]

theorem central (r : ℝ) (A : Light) :
    Commute (average strong (compact r)) (op V A) := by
  apply ContinuousLinearMap.ext
  intro x
  change avg V (bump r) (V A x) = op V A (avg V (bump r) x)
  unfold avg
  rw [← (op V A).integral_comp_comm (integrable strong (compact r) x)]
  let T := rotate (spin A)
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have b : bump r (T u) = bump r u := by simp [bump,T.norm_map]
  have e : V (shear (T u)) (V A x) = V A (V (shear u) x) := by
    change (V (shear (T u)) * V A) x = (V A * V (shear u)) x
    rw [← map_mul,← map_mul,LightPlane.conjugate]
    rfl
  dsimp only
  rw [b,e,← Complex.coe_smul,← Complex.coe_smul,map_smul]
  rfl

include strong in
theorem nonzero {x : H} (n : x ≠ 0) : ∃ r : ℝ, avg V (bump r) x ≠ 0 := by
  let z (u : ℂ) := (inner ℂ x (V (shear u) x)).re
  have c : Continuous z := Complex.continuous_re.comp
    (continuous_const.inner ((strong x).comp shear_cont))
  have p : 0 < z 0 := by
    change 0 < (inner ℂ x (V (shear 0) x)).re
    rw [shear_zero,map_one]
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr n)).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) x)
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt (x := 0) (Ioi_mem_nhds p))
  have nn : 0 ≤ fun u => bump r u * z u := by
    intro u
    change 0 ≤ max (r-‖u‖) 0 * z u
    rcases lt_or_ge ‖u‖ r with h|h
    · exact mul_nonneg (le_max_right _ _) (le_of_lt (b (by simpa using h)))
    rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
  have pos : 0 < ∫ u, bump r u * z u :=
    ( (bump r).continuous.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (compact r).mul_right nn (x := 0) (by simpa [bump,hr.le] using mul_ne_zero hr.ne' p.ne')
  refine ⟨r,fun h => pos.ne' ?_⟩
  let T := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
  have e := T.integral_comp_comm (integrable strong (compact r) x)
  change _ = T (avg V (bump r) x) at e
  rw [h,map_zero] at e
  simp only [map_smul,smul_eq_mul] at e
  exact e

include strong in
theorem scalar [Nontrivial H] (cyc : Cyclic V) :
    ∃ (r : ℝ) (a : ℂ), a ≠ 0 ∧ ∀ x, avg V (bump r) x = a • x := by
  obtain ⟨x,n⟩ := exists_ne (0:H)
  obtain ⟨r,nr⟩ := nonzero strong n
  obtain ⟨a,eq⟩ := ComplexSchur.scalar cyc _ (central strong r)
  have e (y : H) : avg V (bump r) y = a • y :=
    congrArg (fun F : H →L[ℂ] H => F y) eq
  exact ⟨r,a,fun h => nr (by rw [e,h,zero_smul]),e⟩

end
end FromAxioms.RadialAverage
