import math.EhrenfestFlow
import math.Schrodinger3

/-!
# From the three-dimensional wave equation to the mean motion

Identify the Schwartz Laplacian with the three second derivatives used
by `Schrodinger3`. The pointwise time derivative agrees almost everywhere
with the strong L² derivative by taking a subsequence of difference
quotients. The pointwise formulation therefore gives the same equations
for observables as the Hilbert space formulation.
-/
namespace Theory.EhrenfestWave
noncomputable section
open ForceVariance MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff
open PacketOperators PacketHamiltonian Filter Topology
variable {V : Space → ℝ} {B L m : ℝ}

open Ehrenfest

theorem line (f : Packet) (x u : Space) :
    deriv (fun r : ℝ => f (x + r • u)) = fun r => (∂_{u} f) (x + r • u) := by
  funext r
  have he : HasDerivAt (fun s : ℝ => x + s • u) u r := by
    simpa using ((hasDerivAt_id' r).smul_const u).const_add x
  exact ((f.differentiable _).hasFDerivAt.comp_hasDerivAt r he).deriv

theorem free (m : ℝ) (f : Packet) (x : Space) :
    kinetic m f x = Schrodinger3.free m f x := by
  have hl : Schrodinger3.laplacian f x = (Δ f) x := by
    rw [Schrodinger3.laplacian, SchwartzMap.laplacian_eq_sum e, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [QuantumField.second, line, zero_smul, add_zero, add_apply,
      e, EuclideanSpace.basisFun_apply, Schrodinger3.axis]
  rw [Schrodinger3.free, hl, kinetic, smul_apply, smul_eq_mul]
  ring

theorem derivative_ae {ψ : ℝ → Packet} {t : ℝ} {d : H}
    (hd : HasDerivAt (fun s => state (ψ s)) d t)
    (hp : ∀ x, DifferentiableAt ℝ (fun s => ψ s x) t) :
    ∀ᵐ x, d x = deriv (fun s => ψ s x) t := by
  let q (s : ℝ) := slope (fun r => state (ψ r)) t s
  have he (s) : ∀ᵐ x, q s x = slope (fun r => ψ r x) t s := by
    simp only [q, slope_def_module]
    filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (state (ψ s) - state (ψ t)),
      Lp.coeFn_sub (state (ψ s)) (state (ψ t)), (ψ s).coeFn_toLp two_ne_zero volume,
      (ψ t).coeFn_toLp two_ne_zero volume] with x ha hb hs ht
    change state (ψ s) x = _ at hs
    change state (ψ t) x = _ at ht
    rw [ha, Pi.smul_apply, hb, Pi.sub_apply, hs, ht]
  have hq : Tendsto q (𝓝[≠] t) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hd
  obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae'
  filter_upwards [hlim, ae_all_iff.mpr (fun i => he (s i))] with x hx hx'
  apply tendsto_nhds_unique hx
  exact ((hasDerivAt_iff_tendsto_slope.mp (hp x).hasDerivAt).comp hs).congr'
    (Eventually.of_forall fun i => (hx' i).symm)

/-- The pointwise equation with a potential implies the strong
Schrödinger equation whenever the time derivative exists in L². -/
theorem of_residual (h : Regular V B L) {ψ : ℝ → Packet}
    (hc : Continuous ψ) (hd : Differentiable ℝ (fun s => state (ψ s)))
    (hp : ∀ t x, DifferentiableAt ℝ (fun s => ψ s x) t)
    (hw : ∀ t x, Schrodinger3.residual m (fun s => ⇑(ψ s)) t x = V x * ψ t x) :
    Evolves h m ψ := by
  constructor
  · intro t
    apply (hd t).hasDerivAt.congr_deriv
    apply Lp.ext
    filter_upwards [derivative_ae (hd t).hasDerivAt (hp t),
      Lp.coeFn_smul (-Complex.I) (hamiltonian h m (ψ t)), represented h m (ψ t)]
      with x hx hs hf
    rw [hx, hs, Pi.smul_apply, hf, free, smul_eq_mul, PacketDomain.interaction]
    have he := hw t x
    unfold Schrodinger3.residual at he
    linear_combination -Complex.I * he + deriv (fun s => ψ s x) t * Complex.I_sq
  · intro j
    exact state.continuous.comp ((smulLeftCLM ℂ (fun x : Space => (x j : ℂ))).continuous.comp hc)
  · intro j
    exact state.continuous.comp (((continuous_lineDerivOp (e j)).comp hc).const_smul (-Complex.I))

/-- Newton's equation for the mean position, with an error controlled
by the spatial spread of the same packet. -/
theorem classical_error (h : Regular V B L) (hm : 0 < m) {ψ : ℝ → Packet}
    (hc : Continuous ψ) (hd : Differentiable ℝ (fun s => state (ψ s)))
    (hp : ∀ t x, DifferentiableAt ℝ (fun s => ψ s x) t)
    (hw : ∀ t x, Schrodinger3.residual m (fun s => ⇑(ψ s)) t x = V x * ψ t x)
    (hψ : ∫ x, density (ψ 0) x = 1) (t : ℝ) :
    let q := fun s => center (ψ s)
    ‖m • deriv (deriv q) t - force V (q t)‖ ≤ L * Real.sqrt (variance (density (ψ t))) := by
  have ev := of_residual h hc hd hp hw
  dsimp only
  rw [acceleration hm ev t]
  exact estimate h (ψ t) ((probability ev t 0).trans hψ)

end
end Theory.EhrenfestWave
