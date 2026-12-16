import FromAxioms.DiracEvolution

/-!
# The causal conserved current of a Dirac solution

Take c = ℏ = 1. The symbol at zero momentum gives the mass operator.
At zero mass the symbol in any unit direction is an isometry. These
facts give the continuity equation and the sharp current bound.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

abbrev Event := ℝ × X
abbrev Field := Event → S

def velocity (i : Fin 3) : Op := (free 0).velocity i

def waveNumber (n : X) := (2 * Real.pi)⁻¹ • n

theorem physical_freq (n : X) (i : Fin 3) : freq (waveNumber n) i = n i := by
  rw [waveNumber,freq,real_inner_smul_left]
  simp [basis,EuclideanSpace.inner_single_right]
  field_simp

theorem directional (n : X) (v : S) :
    D 0 (waveNumber n) v = ∑ i, n i • velocity i v := by
  simp only [D,multiplier,physical_freq,_root_.add_apply,_root_.sum_apply,
    _root_.smul_apply,Complex.coe_smul]
  simp [velocity,free]

theorem directional_axis (i : Fin 3) (v : S) :
    D 0 (waveNumber (basis i)) v = velocity i v := by
  rw [directional]
  simp [basis,ite_smul]

theorem velocity_symm (i : Fin 3) (u v : S) :
    ⟪velocity i u,v⟫_ℝ = ⟪u,velocity i v⟫_ℝ := by
  have h := hermitian 0 (waveNumber (basis i)) u v
  change ⟪D _ _ u,v⟫_ℂ = ⟪u,D _ _ v⟫_ℂ at h
  rw [directional_axis,directional_axis] at h
  exact (real_inner_eq_re_inner ℂ _ _).trans
    ((congrArg RCLike.re h).trans (real_inner_eq_re_inner ℂ _ _).symm)

theorem wave_energy (n : X) : energy 0 (waveNumber n) = ‖n‖ := by
  simp only [energy,physical_freq,zero_pow (by decide : 2 ≠ 0),zero_add]
  conv => rhs; rw [← Real.sqrt_sq (norm_nonneg n),EuclideanSpace.norm_sq_eq]
  simp

theorem velocity_norm (n : X) (v : S) : ‖D 0 (waveNumber n) v‖ = ‖n‖ * ‖v‖ := by
  have he := hermitian 0 (waveNumber n) v (D 0 (waveNumber n) v)
  change ⟪D 0 (waveNumber n) v,D 0 (waveNumber n) v⟫_ℂ =
    ⟪v,D 0 (waveNumber n) (D 0 (waveNumber n) v)⟫_ℂ at he
  rw [square,wave_energy,inner_smul_right,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,← mul_pow] at he
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  apply Complex.ofReal_injective
  simp only [ofReal_pow,ofReal_mul]
  exact he

def density (u : S) : ℝ := ‖u‖^2
def flow (u : S) : X := WithLp.toLp 2 (fun i => ⟪u,velocity i u⟫_ℝ)

theorem current_pair (n : X) (u : S) :
    ⟪flow u,n⟫_ℝ = ⟪u,D 0 (waveNumber n) u⟫_ℝ := by
  rw [directional,inner_sum,PiLp.inner_apply]
  simp [flow,real_inner_smul_right]

theorem causal (u : S) : ‖flow u‖ ≤ density u := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm u (D 0 (waveNumber (flow u)) u))
  rw [← current_pair,real_inner_self_eq_norm_sq,velocity_norm] at h
  unfold density
  rcases (norm_nonneg (flow u)).eq_or_lt with ha|ha
  · rw [← ha]; positivity
  exact le_of_mul_le_mul_left (by nlinarith) ha


def rho (ψ : Field) (p : Event) := density (ψ p)
def j (ψ : Field) (i : Fin 3) (p : Event) := ⟪ψ p,velocity i (ψ p)⟫_ℝ

/-- The free Dirac equation solved for the time derivative. -/
structure Solution (m : ℝ) (ψ : Field) : Prop where
  regular : ContDiff ℝ 1 ψ
  pde : ∀ p, fderiv ℝ ψ p (1,0) =
    (-I) • (free m).mass (ψ p) - ∑ i, velocity i (fderiv ℝ ψ p (0,basis i))

theorem mass_term (m : ℝ) (v : S) :
    ⟪v,(-I) • (free m).mass v⟫_ℝ = 0 := by
  have h := hermitian m 0 v v
  simp [multiplier,freq] at h
  have hh := inner_conj_symm (𝕜 := ℂ) v ((free m).mass v)
  have hz : (⟪v,(free m).mass v⟫_ℂ).im = 0 := by
    rw [h] at hh
    have him := congrArg Complex.im hh
    rw [conj_im] at him
    linarith
  refine (real_inner_eq_re_inner ℂ v ((-I) • (free m).mass v)).trans ?_
  rw [inner_smul_right]
  change (-I * ⟪v,(free m).mass v⟫_ℂ).re = _
  simp [hz]

namespace Solution
variable {m : ℝ} {ψ : Field} (h : Solution m ψ)
include h

theorem rho_reg : ContDiff ℝ 1 (rho ψ) := h.regular.norm_sq (𝕜 := ℝ)

theorem j_reg (i : Fin 3) : ContDiff ℝ 1 (j ψ i) :=
  h.regular.inner ℝ (((velocity i).restrictScalars ℝ).contDiff.comp h.regular)

theorem density_deriv (p w : Event) :
    fderiv ℝ (rho ψ) p w = 2 * ⟪ψ p,fderiv ℝ ψ p w⟫_ℝ := by
  unfold rho density
  rw [((h.regular.differentiable one_ne_zero p).hasFDerivAt.norm_sq).fderiv]
  simp

theorem current_deriv (p w : Event) (i : Fin 3) :
    fderiv ℝ (j ψ i) p w = 2 * ⟪ψ p,velocity i (fderiv ℝ ψ p w)⟫_ℝ := by
  have hd := (h.regular.differentiable one_ne_zero p).hasFDerivAt
  have hv := (((velocity i).restrictScalars ℝ).hasFDerivAt.comp p hd)
  have he := (hd.inner ℝ hv).fderiv
  change fderiv ℝ (j ψ i) p = _ at he
  rw [he,ContinuousLinearMap.comp_apply,fderivInnerCLM_apply]
  change ⟪ψ p,velocity i (fderiv ℝ ψ p w)⟫_ℝ + ⟪fderiv ℝ ψ p w,velocity i (ψ p)⟫_ℝ = _
  rw [real_inner_comm (velocity i (ψ p)),velocity_symm,two_mul]

theorem continuity_equation (p : Event) :
    fderiv ℝ (rho ψ) p (1,0) + ∑ i, fderiv ℝ (j ψ i) p (0,basis i) = 0 := by
  simp only [h.density_deriv,h.current_deriv,h.pde,inner_sub_right,mass_term,inner_sum,
    ← Finset.mul_sum]
  ring
end Solution


end
end FromAxioms.DiracHamiltonian
