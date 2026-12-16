import FromAxioms.SpinLabels

/-!
# Spatial parity on massless helicity representations

First reflect the y coordinate. This leaves the standard light ray fixed
and acts by complex conjugation on SL(2,ℂ). The normalized charts in
SpinOrbit respect this reflection. A half turn about y then gives parity.
-/

namespace FromAxioms.HelicityReflection
noncomputable section
open SpinFrame SpinPoincare SpinOrbit Wigner Matrix SpinWave MeasureTheory
open scoped ComplexConjugate

def mirrorFrame := mkFrame Helicity.mirror Helicity.mirror_isFrame Helicity.mirror_time
def reflect (x : Four) := Helicity.mirror *ᵥ x
def mirror (p : Shell 0) := mirrorFrame • p
def bar : Spinor →* Spinor := Matrix.SpecialLinearGroup.map (starRingEnd ℂ)

theorem bar_mat (A : Spinor) : mat (bar A) = (mat A).map conj := rfl

theorem bar_bar (A : Spinor) : bar (bar A) = A := by
  apply mat_injective
  ext i j
  simp [bar_mat]

theorem reflect_twice (x : Four) : reflect (reflect x) = x := by
  rw [reflect,reflect,mulVec_mulVec,Helicity.mirror_mul_mirror,one_mulVec]

theorem reflected (p : Shell 0) : (mirror p).momentum = reflect p.momentum := rfl

theorem mirror_twice (p : Shell 0) : mirror (mirror p) = p :=
  Shell.ext (reflect_twice _)

theorem reflect_coords (x : Four) : reflect x = ![x 0, x 1, -x 2, x 3] := by
  ext i
  fin_cases i <;> simp [reflect,Helicity.mirror,mulVec,dotProduct,Fin.sum_univ_four]

theorem reflect_pack (x : Four) : pack (reflect x) = (pack x).map conj := by
  rw [reflect_coords]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pack]

theorem covariance (A : Spinor) (x : Four) :
    reflect (matrix A *ᵥ x) = matrix (bar A) *ᵥ reflect x := by
  apply SpinFrame.injective
  rw [reflect_pack,SpinFrame.covariance,SpinFrame.covariance,reflect_pack,bar_mat,
    Matrix.map_mul,Matrix.map_mul,Matrix.conjTranspose_map (starRingEnd ℂ) (fun z => rfl)]

theorem mirror_smul (A : Spinor) (p : Shell 0) :
    mirror (A • p) = bar A • mirror p := Shell.ext (covariance A _)

theorem mirror_ray : mirror lightRay = lightRay := by
  apply Shell.ext
  rw [reflected,reflect_coords]
  ext i
  fin_cases i <;> simp [lightRay,Gauge.q]

theorem bar_flip : bar SpinOrbit.flip = SpinOrbit.flip := by
  apply mat_injective
  ext i j
  rw [bar_mat]
  fin_cases i <;> fin_cases j <;> simp [SpinOrbit.flip,mat]

theorem mirror_triangle (p : Shell 0) :
    triangle lightRay (mirror p) = (triangle lightRay p).map conj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangle,reflected,reflect_coords]

theorem mirror_lift (p : Shell 0) :
    lift lightRay massless (mirror p) = bar (lift lightRay massless p) := by
  have ha : Axial lightRay := ⟨rfl,rfl,by change (0:ℝ)<1+1;norm_num⟩
  apply mat_injective
  rw [bar_mat,lift_mat _ _ ha,lift_mat _ _ ha,chart,chart]
  have h0 : (mirror p).momentum 0 = p.momentum 0 := by rw [reflected,reflect_coords];rfl
  have h3 : (mirror p).momentum 3 = p.momentum 3 := by rw [reflected,reflect_coords];rfl
  rw [h0,h3]
  split
  · exact mirror_triangle p
  · rw [Matrix.map_mul,← bar_mat,map_inv,bar_flip,
      show SpinOrbit.flip • mirror p = mirror (SpinOrbit.flip • p) by rw [mirror_smul,bar_flip],
      mirror_triangle]

theorem mirror_section (p : Shell 0) :
    representatives lightRay massless (mirror p) = bar (representatives lightRay massless p) := by
  have he := mirror_lift lightRay
  rw [mirror_ray] at he
  rw [representatives,representatives,map_mul,map_inv,mirror_lift,← he]


def reflectMotion : Lifted →* Lifted where
  toFun g := ⟨reflect g.shift,bar g.linear⟩
  map_one' := Motion.ext (show reflect 0 = 0 by rw [reflect,mulVec_zero]) (map_one bar)
  map_mul' g h := by
    refine Motion.ext ?_ (map_mul bar g.linear h.linear)
    change reflect (g.shift + matrix g.linear *ᵥ h.shift) =
      reflect g.shift + matrix (bar g.linear) *ᵥ reflect h.shift
    rw [← covariance,reflect,mulVec_add]
    rfl

theorem mirror_phase (a : Four) (p : Shell 0) : phase (reflect a) (mirror p) = phase a p := by
  rw [phase,phase,reflected,reflect,reflect,← vecMul_transpose,← dotProduct_mulVec,
    mulVec_mulVec,mulVec_mulVec,Helicity.mirror_isFrame.eq]

theorem exchange (n : ℤ) (h k : SpinLittle.Light) (e : k.val = bar h.val) (z : ℂ) :
    helicity (-n) k z = helicity n h z := by
  have hn : ‖SpinLittle.entry h‖ = 1 := by
    obtain ⟨a,b,t,rfl⟩ := SpinLittle.exists_move h
    rw [SpinLittle.entry_move,Complex.norm_exp_ofReal_mul_I]
  have he : SpinLittle.entry k = (SpinLittle.entry h)⁻¹ := by
    rw [Complex.inv_eq_conj hn]
    change mat k.val 1 1 = conj (mat h.val 1 1)
    rw [e,bar_mat]
    rfl
  rw [helicity_apply,helicity_apply]
  simp only [HelicityCover.spin,MonoidHom.comp_apply,zpowGroupHom_apply,
    Units.val_zpow_eq_zpow_val,neg_neg]
  change SpinLittle.entry k ^ n * z = SpinLittle.entry h ^ (-n) * z
  rw [he,_root_.inv_zpow,_root_.zpow_neg]

theorem wave_reflection (n : ℤ) (g : Lifted) (f : Shell 0 → ℂ) (p : Shell 0) :
    lightParticle (-n) (reflectMotion g) (f ∘ mirror) (mirror p) = lightParticle n g f p := by
  change wave _ _ (helicity (-n)) (reflectMotion g) (f ∘ mirror) _ =
    wave _ _ (helicity n) g f _
  rw [wave_apply,wave_apply,induced_apply,induced_apply]
  rw [show (reflectMotion g).shift = reflect g.shift from rfl,mirror_phase,
    show (reflectMotion g).linear = bar g.linear from rfl,← map_inv,← mirror_smul,
    Function.comp_apply,mirror_twice]
  congr 1
  apply exchange
  rw [wignerElement_coe,wignerElement_coe,← mirror_smul,mirror_section,mirror_section,
    map_mul,map_mul,map_inv]


end
end FromAxioms.HelicityReflection

/-! ## Measure preservation and unitary reflection of wave packets -/

namespace FromAxioms.HelicityReflection
noncomputable section
open SpinFrame SpinPoincare SpinOrbit Wigner Matrix SpinWave MeasureTheory
open scoped ComplexConjugate
open ParticleHilbert Filter
open scoped ENNReal

theorem measurable : Measurable mirror := by
  apply Continuous.measurable
  apply BorelFrames.shell_continuous.mpr
  exact (continuous_const (y := Helicity.mirror)).matrix_mulVec BorelFrames.continuous_momentum

open ShellMeasure in
theorem invariant : MeasurePreserving mirror ShellMeasure.light ShellMeasure.light := by
  refine ⟨measurable,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  let M := mirrorFrame
  have hm : Measurable (fun p => f (mirror p)) := hf.comp measurable
  rw [lintegral_map hf measurable,formula _ light_measurable hm,formula _ light_measurable hf]
  have e := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume LightMeasure.measurable
    (fun v h => (LightMeasure.jacobian M h).1.hasFDerivWithinAt) (LightMeasure.injective M)
    (fun v => density 0 v * f (LightMeasure.point v))
  rw [LightMeasure.image] at e
  rw [e]
  apply setLIntegral_congr_fun LightMeasure.measurable
  intro v hv
  have a : 0 < energyOf 0 v := hv
  have b : 0 < energyOf 0 (LightMeasure.flow M v) := LightMeasure.maps M hv
  simp only [density,(LightMeasure.jacobian M hv).2,LightMeasure.moves M hv,← mul_assoc,
    ← ENNReal.ofReal_mul (div_pos b a).le]
  rw [show energyOf 0 (LightMeasure.flow M v) / energyOf 0 v *
    (energyOf 0 (LightMeasure.flow M v))⁻¹ = (energyOf 0 v)⁻¹ by field_simp]
  rfl

def pull : LightSpace →ₗᵢ[ℂ] LightSpace := Lp.compMeasurePreservingₗᵢ ℂ mirror invariant

theorem pull_ae (f : LightSpace) :
    ⇑(pull f) =ᵐ[ShellMeasure.light] ⇑f ∘ mirror := Lp.coeFn_compMeasurePreserving f invariant

theorem pull_twice (f : LightSpace) : pull (pull f) = f := by
  apply Lp.ext
  refine (pull_ae _).trans ((invariant.quasiMeasurePreserving.ae_eq_comp (pull_ae f)).trans ?_)
  exact Eventually.of_forall fun p => congrArg f (mirror_twice p)

def unitaryMirror : LightSpace ≃ₗᵢ[ℂ] LightSpace :=
  LinearIsometryEquiv.ofSurjective pull (fun f => ⟨pull f,pull_twice f⟩)

theorem intertwine (n : ℤ) (g : Lifted) (f : LightSpace) :
    unitaryMirror (light n g f) = light (-n) (reflectMotion g) (unitaryMirror f) := by
  apply Lp.ext
  refine (pull_ae _).trans ((invariant.quasiMeasurePreserving.ae_eq_comp (light_ae n g f)).trans ?_)
  refine EventuallyEq.trans ?_ (light_ae _ _ _).symm
  have hb := (ShellMeasure.light_invariant (reflectMotion g).linear⁻¹).quasiMeasurePreserving
  filter_upwards [hb.ae_eq_comp (pull_ae f)] with p hp
  have e := wave_reflection n g f (mirror p)
  rw [mirror_twice] at e
  change lightParticle n g f (mirror p) = lightParticle (-n) (reflectMotion g) (pull f) p
  rw [← e]
  change wave _ _ _ _ _ _ = wave _ _ _ _ _ _
  rw [wave_apply,wave_apply,induced_apply,induced_apply]
  rw [show pull f ((reflectMotion g).linear⁻¹ • p) = (⇑f ∘ mirror) _ from hp]


end
end FromAxioms.HelicityReflection
