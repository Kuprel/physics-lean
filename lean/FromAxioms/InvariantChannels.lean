import FromAxioms.ShellMeasure

/-!
# Relativistically normalized channels for scattering packets

The one-particle shell measure of `ShellMeasure` is d³p/E. We include
1/(2(2π)³) per particle, take products, and divide by the factorial
of the multiplicity of each indistinguishable species. Discrete labels
such as polarization are separate summands. Conservation of total
four-momentum acts in the transition kernel.
-/
namespace FromAxioms.Optical
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
open SpinFrame

structure Channel where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  [sf : SFinite μ]
  transform : Spinor → X → X
  invariant : ∀ A, MeasurePreserving (transform A) μ μ

attribute [instance] Channel.meas Channel.sf

def normalization := ENNReal.ofReal (1 / (2 * (2*Real.pi)^3))

def massive {m : ℝ} (hm : 0 < m) : Channel where
  X := Wigner.Shell m
  μ := normalization • ShellMeasure.massive hm
  transform A p := A • p
  invariant A := (ShellMeasure.massive_invariant hm A).smul_measure _

def massless : Channel where
  X := Wigner.Shell 0
  μ := normalization • ShellMeasure.light
  transform A p := A • p
  invariant A := (ShellMeasure.light_invariant A).smul_measure _

def Channel.pair (C D : Channel) : Channel where
  X := C.X × D.X
  μ := C.μ.prod D.μ
  transform A := Prod.map (C.transform A) (D.transform A)
  invariant A := (C.invariant A).prod (D.invariant A)

def Channel.identical (C : Channel) (n : ℕ) : Channel where
  X := C.X
  μ := ENNReal.ofReal (1 / (n.factorial : ℝ)) • C.μ
  transform := C.transform
  invariant A := (C.invariant A).smul_measure _

def twoScalars {m : ℝ} (hm : 0 < m) := ((massive hm).pair (massive hm)).identical 2

abbrev Channel.packet (C : Channel) := Lp ℂ 2 C.μ
abbrev States {ι : Type*} (C : ι → Channel) := lp (fun i => (C i).packet) 2


/-- The direct sum includes all specified channels, with absolute
convergence of the sum of their integrated overlaps. -/
theorem channel_overlap {ι : Type*} {C : ι → Channel} (x y : States C) :
    HasSum (fun i => ∫ p, conj ((x i) p) * (y i) p ∂(C i).μ) ⟪x,y⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) x y).congr_fun fun i => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with p
  rw [RCLike.inner_apply,mul_comm]

theorem channel_norm {ι : Type*} {C : ι → Channel} (x : States C) :
    HasSum (fun i => ∫ p, ‖(x i) p‖^2 ∂(C i).μ) (‖x‖^2) := by
  have h := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) x x)
  rw [inner_self_eq_norm_sq_to_K] at h
  have he : Complex.reCLM ((‖x‖ : ℂ)^2) = ‖x‖^2 := by rw [← Complex.ofReal_pow]; rfl
  erw [he] at h
  refine h.congr_fun fun i => ?_
  rw [L2.inner_def]
  symm
  change RCLike.re (∫ p, ⟪(x i) p,(x i) p⟫_ℂ ∂(C i).μ) = _
  rw [← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards with p
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re]


end
end FromAxioms.Optical
