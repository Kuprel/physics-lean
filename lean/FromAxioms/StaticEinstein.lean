import FromAxioms.HarmonicGauge
import FromAxioms.YukawaSource

/-!
# The static linearized Einstein equation with a point mass

Use c = 1 and Gᵢⱼ = 8πG Tᵢⱼ. Take the free-space Green solution with
no added homogeneous field. Spatial derivatives act weakly on Schwartz
tests and time derivatives vanish. Thus the field equation includes
the origin, where the source is concentrated.
-/
namespace FromAxioms.StaticEinstein
noncomputable section
open Set MeasureTheory Real FourierTransform QEDCoulomb
open scoped SchwartzMap

open LineDeriv Laplacian HarmonicGauge
abbrev Test := 𝓢(Space, ℂ)
abbrev Weak := Test →ₗ[ℝ] ℂ

def partialSpace (v : Space) : Module.End ℝ Weak where
  toFun F := {
    toFun := fun φ => -F (∂_{v} φ)
    map_add' := by intro f g; rw [lineDerivOp_add, map_add, neg_add]
    map_smul' := by intro r f; simp [lineDerivOp_smul] }
  map_add' F H := by ext f : 1; exact neg_add _ _
  map_smul' c F := by ext f : 1; exact (smul_neg c _).symm

def D : Index → Module.End ℝ Weak :=
  Fin.cases 0 (fun i => partialSpace (EuclideanSpace.basisFun (Fin 3) ℝ i))

theorem commute_test (u v : Space) (φ : Test) :
    ∂_{u} (∂_{v} φ) = ∂_{v} (∂_{u} φ) := by
  have h : 𝓕 (∂_{u} (∂_{v} φ)) = 𝓕 (∂_{v} (∂_{u} φ)) := by
    ext x : 1
    have hp (w : Space) : Function.HasTemperateGrowth (fun x => inner ℝ x w) := by fun_prop
    simp only [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hp u), SchwartzMap.smulLeftCLM_apply_apply (hp v)]
    simp
    ring
  simpa only [fourierInv_fourier_eq] using congrArg (fun f : Test => 𝓕⁻ f) h

theorem commute : Commutes D := by
  intro i j F
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact (map_zero _).symm
  · exact map_zero _
  · ext φ : 1
    exact congrArg (fun f => - -F f) (commute_test _ _ _)

theorem laplacian (F : Weak) (φ : Test) : box D F φ = F (Δ φ) := by
  rw [wave, SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ),
    Fin.sum_univ_four, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2, Forces.sgn_3,
    one_smul, one_smul, one_smul, Fin.sum_univ_three, map_add, map_add]
  have h (i : Fin 3) : D i.succ (D i.succ F) φ =
      F (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} φ)) :=
    neg_neg _
  simp only [LinearMap.add_apply, show D 0 = 0 from rfl, LinearMap.zero_apply, smul_zero,
    zero_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h 0) (h 1)) (h 2)

def delta : Weak where
  toFun φ := φ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def density (W : Space → ℝ) (hw : ∀ φ : Test, Integrable fun x => W x • φ x) : Weak where
  toFun φ := ∫ x, W x • φ x
  map_add' φ ψ := by
    simp only [add_apply, smul_add]
    exact integral_add (hw φ) (hw ψ)
  map_smul' c φ := by
    simp only [smul_apply, RingHom.id_apply]
    rw [← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => smul_comm _ _ _)

def green := density (YukawaSource.kernel 0) (YukawaSource.integrable le_rfl)

theorem poisson : box D green = -delta := by
  ext φ : 1
  rw [laplacian, LinearMap.neg_apply]
  have h : green (YukawaSource.operator 0 φ) = delta φ := YukawaSource.point_source le_rfl φ
  simp only [YukawaSource.operator, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_smul, add_zero, map_neg] at h
  simpa using congrArg Neg.neg h

def rest (F : Weak) : Tensor Weak := fun i j => if i = 0 ∧ j = 0 then F else 0
def source (M : ℝ) := rest (M • delta)
def metric (G M : ℝ) := HarmonicGauge.reverse (rest ((16 * π * G * M) • green))

theorem harmonic (G M : ℝ) : constraint D (metric G M) = 0 := by
  funext j
  rw [constraint, metric, involution]
  simp [HarmonicGauge.div, Fin.sum_univ_four, rest, show D 0 = 0 from rfl]

theorem static_field (G M : ℝ) :
    einstein D (metric G M) = (8 * π * G) • source M := by
  have hs (i j) : metric G M i j = metric G M j i := by
    by_cases he : i = j
    · rw [he]
    simp [metric, HarmonicGauge.reverse, rest, Forces.eta, he, Ne.symm he, and_comm]
  apply (sourced D commute _ _ hs (harmonic G M) _).mpr
  intro i j
  rw [metric, involution]
  unfold source rest
  split_ifs
  · rw [map_smul, poisson]
    module
  · simp

/-- Trace reversal makes all four diagonal entries equal. -/
theorem isotropic (G M : ℝ) (i j : Index) :
    metric G M i j = if i = j then (8 * π * G * M) • green else 0 := by
  have ht (F : Weak) : trace (rest F) = -F := by
    simp [trace, rest, Forces.sgn_0]
  rw [metric, HarmonicGauge.reverse, ht]
  by_cases he : i = j
  · subst j
    fin_cases i <;> simp [rest, Forces.eta, Forces.sgn] <;> module
  · have hn : ¬(i = 0 ∧ j = 0) := fun h => he (h.1.trans h.2.symm)
    simp [rest, Forces.eta, he, hn]

/-- In the static metric convention g₀₀ = −1 − 2Φ. -/
def phi (G M : ℝ) (x : Space) := -(4 * π * G * M) * YukawaSource.kernel 0 x

theorem time_component (G M : ℝ) (φ : Test) :
    metric G M 0 0 φ = ∫ x, (-2 * phi G M x) • φ x := by
  rw [isotropic, if_pos rfl, LinearMap.smul_apply]
  change (8 * π * G * M) • (∫ x, YukawaSource.kernel 0 x • φ x) = _
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_smul, phi]
  congr 1
  ring

theorem potential (G M : ℝ) (x : Space) : phi G M x = -(G*M) / ‖x‖ := by
  rw [phi, YukawaSource.coulomb, QEDCoulomb.potential]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  field_simp

theorem newton_poisson (G M : ℝ) (φ : Test) :
    (∫ x, phi G M x • (Δ φ) x) = (4*π*G*M) • φ 0 := by
  simp only [phi, mul_smul, integral_smul]
  have he := congrArg (fun W : Weak => W φ) poisson
  change box D green φ = -(φ 0) at he
  rw [laplacian] at he
  change _ • green (Δ φ) = _
  rw [he, smul_neg, neg_smul, neg_neg]
  simp only [mul_smul]

end
end FromAxioms.StaticEinstein
