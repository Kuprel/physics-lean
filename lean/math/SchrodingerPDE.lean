import math.SchrodingerPotential
import math.SchrodingerFree

/-!
# The spatial Schrödinger equation with a time-dependent potential

On any finite-dimensional real inner product space, let V be measurable in space, continuous in time at almost every
point and essentially bounded on each compact time interval. For every L² datum at any time, the equation
i∂ₜψ = −cΔψ + V(t,x)ψ then has one continuous L² solution in the sense of Schwartz tests. Its two-time evolution is
unitary. The statement below uses only spatial integrals and scalar
derivatives. The interaction picture and the free group are conclusions.
-/
namespace Theory.SchrodingerMath.Potential
noncomputable section
open Complex MeasureTheory SchwartzMap Laplacian Interaction
open Theory.SchrodingerMath.Fourier
open scoped InnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable (c : ℝ) {V : ℝ → X → ℝ}

/-- Spatial derivatives fall on the test. The potential can be
discontinuous in space and the initial state can be any L² function. -/
def PDE (c : ℝ) (V : ℝ → X → ℝ) (ψ : ℝ → Space X) : Prop :=
  Continuous ψ ∧ ∀ f : 𝓢(X, ℂ), ∀ t,
    HasDerivAt (fun s => ∫ x, star (f x) * ψ s x)
      (I * c * (∫ x, star (Δ f x) * ψ t x) -
       I * (∫ x, star (f x) * (V t x : ℂ) * ψ t x)) t

theorem free_tests :
    Tests (evolution (X := X) (Free.growth c)) (fun f : 𝓢(X, ℂ) => f.toLp 2 volume)
      (fun f => (-(c : ℂ)) • (Δ f).toLp 2 volume) :=
  ⟨denseRange_toLpCLM ENNReal.ofNat_ne_top,Free.laplace_graph c,
    fun f t => ⟨_,invariant (Free.growth c) f t⟩⟩

theorem pairing (f : 𝓢(X, ℂ)) (u : Space X) :
    ⟪f.toLp 2 volume,u⟫_ℂ = ∫ x, star (f x) * u x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp two_ne_zero volume] with x hx
  rw [RCLike.inner_apply,hx,Complex.star_def,mul_comm]

theorem potential_pairing (h : Admissible volume V) (f : 𝓢(X, ℂ)) (u : Space X) (t : ℝ) :
    ⟪f.toLp 2 volume,operator h t u⟫_ℂ = ∫ x, star (f x) * (V t x : ℂ) * u x := by
  rw [pairing]
  refine integral_congr_ae ?_
  filter_upwards [mult_ae (h.slice t) u] with x hx
  rw [operator,hx,mul_assoc]

theorem pde_iff (h : Admissible volume V) (ψ : ℝ → Space X) :
    PDE c V ψ ↔ Tested (fun f : 𝓢(X, ℂ) => f.toLp 2 volume)
      (fun f => (-(c : ℂ)) • (Δ f).toLp 2 volume) (operator h) ψ := by
  unfold PDE Tested
  simp only [inner_smul_left,map_neg,conj_ofReal,potential_pairing]
  simp only [pairing]
  have e (a b : ℂ) : -I * (-(c : ℂ) * a + b) = I * c * a - I * b := by ring
  simp only [e]

/-- Global existence and uniqueness. Neither a propagator nor a domain
condition is among the initial hypotheses. -/
theorem schrodinger (h : Admissible volume V) (a : ℝ) (u : Space X) :
    ∃! ψ : ℝ → Space X, ψ a = u ∧ PDE c V ψ := by
  simp_rw [pde_iff c h]
  exact driven_schrodinger _ (free_tests c) (drive h) a u

theorem integral_solution (h : Admissible volume V) (a : ℝ) (u : Space X) (ψ : ℝ → Space X) :
    ψ a = u ∧ PDE c V ψ ↔ ψ = evolve (evolution (Free.growth c)) (operator h) a u := by
  rw [pde_iff c h]
  constructor
  · rintro ⟨hz,hp⟩
    exact Interaction.unique _ (free_tests c) (drive h) hp (solves _ (free_tests c) (regular h) a u)
      (hz.trans (Interaction.initial _ (regular h) a u).symm)
  · rintro rfl
    exact ⟨Interaction.initial _ (regular h) a u,solves _ (free_tests c) (regular h) a u⟩

theorem unitary_evolution (h : Admissible volume V) :
    ∃! U : ℝ → ℝ → Space X ≃ₗᵢ[ℂ] Space X, (∀ a u, U a a u = u) ∧
      (∀ a u, PDE c V (fun t => U a t u)) ∧
      ∀ a s t u, U s t (U a s u) = U a t u := by
  simp_rw [pde_iff c h]
  exact Interaction.propagator _ (free_tests c) (drive h)

variable {c}

theorem conserved (h : Admissible volume V) {ψ φ : ℝ → Space X}
    (p : PDE c V ψ) (q : PDE c V φ) (s t : ℝ) :
    ⟪ψ t,φ t⟫_ℂ = ⟪ψ s,φ s⟫_ℂ ∧ ‖ψ t‖ = ‖ψ s‖ ∧ dist (ψ t) (φ t) = dist (ψ s) (φ s) := by
  have pu := (integral_solution c h s (ψ s) ψ).mp ⟨rfl,p⟩
  have qu := (integral_solution c h s (φ s) φ).mp ⟨rfl,q⟩
  let W := unitary (evolution (Free.growth c)) (drive h) s t
  have ps : ψ t = W (ψ s) := congrFun pu t
  have qs : φ t = W (φ s) := congrFun qu t
  rw [ps,qs,LinearIsometryEquiv.inner_map_map,W.norm_map,W.isometry.dist_eq]
  exact ⟨rfl,rfl,rfl⟩

theorem zero_iff (ψ : ℝ → Space X) :
    PDE c (fun _ _ => 0) ψ ↔ Free.PDE c ψ := by
  simp only [PDE,Free.PDE,pairing,Complex.ofReal_zero,mul_zero,zero_mul,
    integral_zero,sub_zero]

end
end Theory.SchrodingerMath.Potential
