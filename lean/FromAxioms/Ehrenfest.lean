import FromAxioms.PacketHamiltonian

/-!
# Ehrenfest's equations for moving wave packets

An L² time derivative of the state suffices. For each unbounded
observable A we need continuity of Aψ in L² at the observation time.
Symmetry moves A off the difference quotient. Neither A applied to
the time derivative nor an exchange of a derivative with an improper
integral occurs in this argument.
-/
namespace FromAxioms.Ehrenfest
noncomputable section
open ForceVariance MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff
open PacketOperators PacketHamiltonian Filter Topology
variable {V : Space → ℝ} {B L m : ℝ}


def center (ψ : Packet) := mean (density ψ) id
def momentum (ψ : Packet) : Space := WithLp.toLp 2 fun j => (bracket ψ (P j ψ)).re

theorem position_integral (ψ : Packet) (j : Fin 3) :
    bracket ψ (X j ψ) = ↑(center ψ j) := by
  let q : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  rw [bracket_eq]
  change _ = q (∫ x, density ψ x • x)
  rw [← q.integral_comp_comm (location ψ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change conj (ψ x) * X j ψ x = ↑((density ψ x • x) j)
  rw [X_apply, mul_left_comm, Complex.conj_mul', PiLp.smul_apply, density, smul_eq_mul]
  push_cast
  ring

theorem norm_integral (ψ : Packet) : bracket ψ ψ = ↑(∫ x, density ψ x) := by
  rw [bracket_eq, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Complex.conj_mul', density]

/-- Differentiation on a common symmetric domain. Only the values
of the paths need to lie in the domain of A. -/
theorem expectation {u a : ℝ → H} {d : H} {t : ℝ}
    (hu : HasDerivAt u d t) (ha : ContinuousAt a t)
    (hs : ∀ r s, inner ℂ (a r) (u s) = inner ℂ (u r) (a s)) :
    HasDerivAt (fun s => inner ℂ (u s) (a s))
      (inner ℂ d (a t) + inner ℂ (a t) d) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hu ⊢
  have hc : Tendsto a (𝓝[≠] t) (𝓝 (a t)) := ha.continuousWithinAt
  refine ((hu.inner (𝕜 := ℂ) hc).add (tendsto_const_nhds.inner hu)).congr' ?_
  filter_upwards with s
  simp only [slope_def_module]
  rw [← algebraMap_smul ℂ (s-t)⁻¹ (u s-u t), RCLike.algebraMap_eq_ofReal,
    inner_smul_real_left, inner_smul_real_right,
    inner_sub_left, inner_sub_right, hs t s, hs t t, ← smul_add]
  congr 1
  abel

/-- The strong Schrödinger equation and continuity in the position
and momentum graph norms. -/
structure Evolves (h : Regular V B L) (m : ℝ) (ψ : ℝ → Packet) : Prop where
  equation : ∀ t, HasDerivAt (fun s => state (ψ s))
    (-Complex.I • hamiltonian h m (ψ t)) t
  position : ∀ j, Continuous (fun s => state (X j (ψ s)))
  impulse : ∀ j, Continuous (fun s => state (P j (ψ s)))

variable {h : Regular V B L} {ψ : ℝ → Packet}

theorem change (ev : Evolves h m ψ) (A : Packet → Packet) (t : ℝ)
    (hc : ContinuousAt (fun s => state (A (ψ s))) t)
    (hs : ∀ f g, bracket (A f) g = bracket f (A g)) :
    HasDerivAt (fun s => bracket (ψ s) (A (ψ s))) (rate h m A (ψ t)) t := by
  apply (expectation (ev.equation t) hc (fun r s => hs _ _)).congr_deriv
  rw [rate, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I]
  ring

theorem probability (ev : Evolves h m ψ) (s t : ℝ) :
    (∫ x, density (ψ s) x) = ∫ x, density (ψ t) x := by
  have hd (r) : HasDerivAt (fun u => bracket (ψ u) (ψ u)) 0 r := by
    have h1 := change ev id r (ev.equation r).continuousAt (fun _ _ => rfl)
    simpa [rate, PacketHamiltonian.symmetric] using h1
  have he := is_const_of_deriv_eq_zero (f := fun u => bracket (ψ u) (ψ u))
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t
  simpa only [norm_integral, Complex.ofReal_inj] using he

theorem vector_derivative {q : ℝ → Space} {v : Space} {t : ℝ}
    (hd : ∀ j, HasDerivAt (fun s => q s j) (v j) t) : HasDerivAt q v t := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have he : HasDerivAt (fun s => E (q s)) (E v) t := hasDerivAt_pi.mpr hd
  exact E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t he

/-- First Ehrenfest equation, with the momentum convention p = −i∇. -/
theorem velocity (ev : Evolves h m ψ) (t : ℝ) :
    HasDerivAt (fun s => center (ψ s)) (m⁻¹ • momentum (ψ t)) t := by
  apply vector_derivative
  intro j
  have hd := change ev (X j) t (ev.position j).continuousAt (X_symm j)
  rw [rate_position] at hd
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  simp only [Function.comp_def, Complex.reCLM_apply, position_integral, Complex.ofReal_re,
    Complex.div_ofReal_re] at he
  rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  exact he

/-- Second Ehrenfest equation. The derivative is the average of
the force over the packet's position distribution. -/
theorem impulse (ev : Evolves h m ψ) (t : ℝ) :
    HasDerivAt (fun s => momentum (ψ s)) (mean (density (ψ t)) (force V)) t := by
  apply vector_derivative
  intro j
  have hd := change ev (P j) t (ev.impulse j).continuousAt (P_symm j)
  rw [rate_momentum] at hd
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] at he
  exact he

/-- Both equations and the pointwise error bound. Normalization is
only required at the initial time. -/
theorem equations (hm : 0 < m) (ev : Evolves h m ψ)
    (hψ : ∫ x, density (ψ 0) x = 1) (t : ℝ) :
    m • deriv (fun s => center (ψ s)) t = momentum (ψ t) ∧
    deriv (fun s => momentum (ψ s)) t = mean (density (ψ t)) (force V) ∧
    ‖deriv (fun s => momentum (ψ s)) t - force V (center (ψ t))‖ ≤
      L * Real.sqrt (variance (density (ψ t))) := by
  rw [(velocity ev t).deriv, (impulse ev t).deriv, smul_inv_smul₀ hm.ne']
  exact ⟨rfl, rfl, estimate h (ψ t) ((probability ev t 0).trans hψ)⟩

theorem acceleration (hm : 0 < m) (ev : Evolves h m ψ) (t : ℝ) :
    m • deriv (deriv (fun s => center (ψ s))) t = mean (density (ψ t)) (force V) := by
  have he : deriv (fun s => center (ψ s)) =
      m⁻¹ • (fun s => momentum (ψ s)) := funext fun s => (velocity ev s).deriv
  rw [he, ((impulse ev t).const_smul m⁻¹).deriv, smul_inv_smul₀ hm.ne']

end
end FromAxioms.Ehrenfest
