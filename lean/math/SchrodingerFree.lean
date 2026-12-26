import math.SchrodingerFourier

/-!
# The free Schrödinger equation on Euclidean space

For every real coefficient c, every finite-dimensional real inner product
space and every complex L² initial value, there is exactly one continuous
L² curve satisfying i ∂ₜ ψ = −c Δψ against all Schwartz functions.
No boundary box, plane-wave normalization or eigenbasis is imposed.
-/
namespace Theory.SchrodingerMath.Free
noncomputable section
open MeasureTheory Complex FourierTransform SchwartzMap Laplacian Theory.SchrodingerMath.Fourier
open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Mathlib's Fourier kernel has a factor of 2π. -/
def frequency (c : ℝ) (ξ : X) : ℝ := c * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem growth (c : ℝ) : (frequency (X := X) c).HasTemperateGrowth := by
  unfold frequency
  fun_prop

/-- The spatial differential operator acts on actual smooth functions. -/
def spatial (c : ℝ) (f : 𝓢(X, ℂ)) : 𝓢(X, ℂ) := (-c) • Δ f

theorem symbol (c : ℝ) (f : 𝓢(X, ℂ)) (ξ : X) :
    𝓕 (spatial c f) ξ = (frequency c ξ : ℂ) * 𝓕 f ξ := by
  rw [spatial,laplacian_eq_fourierMultiplierCLM,fourierMultiplierCLM_apply,
    fourier_smul,fourier_smul,fourier_fourierInv_eq,smul_apply,smul_apply,
    smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq X)]
  simp only [frequency,← Complex.coe_smul,smul_eq_mul,ofReal_neg,ofReal_mul]
  ring

theorem spatial_toLp (c : ℝ) (f : 𝓢(X, ℂ)) :
    (spatial c f).toLp 2 volume = (-(c : ℂ)) • (Δ f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(spatial c f).coeFn_toLp two_ne_zero volume,(Δ f).coeFn_toLp two_ne_zero volume,
    Lp.coeFn_smul (-(c : ℂ)) ((Δ f).toLp 2 volume)] with x a b d
  rw [a,d,Pi.smul_apply,b,spatial,smul_apply,← Complex.coe_smul,ofReal_neg]

/-- The free Hamiltonian on its maximal Fourier domain. -/
def hamiltonian (c : ℝ) : Space X →ₗ.[ℂ] Space X :=
  Stone.generator (evolution (growth c))

theorem self_adjoint (c : ℝ) : IsSelfAdjoint (hamiltonian (X := X) c) :=
  Stone.self_adjoint _

theorem laplace_graph (c : ℝ) (f : 𝓢(X, ℂ)) :
    (f.toLp 2 volume, (-(c : ℂ)) • (Δ f).toLp 2 volume) ∈ (hamiltonian c).graph := by
  rw [← spatial_toLp]
  exact on_schwartz (growth c) _ _ (symbol c f)

/-- The equation is stated entirely in the space variables, using
integration by parts to put both spatial derivatives on the test. -/
def PDE (c : ℝ) (ψ : ℝ → Space X) : Prop :=
  Continuous ψ ∧ ∀ f : 𝓢(X, ℂ), ∀ t, HasDerivAt (fun s => ⟪f.toLp 2 volume,ψ s⟫_ℂ)
    (I * c * ⟪(Δ f).toLp 2 volume,ψ t⟫_ℂ) t

theorem pde_iff_weak (c : ℝ) (ψ : ℝ → Space X) :
    PDE c ψ ↔ Weak (hamiltonian c) ψ := by
  rw [PDE,hamiltonian,tests (growth c) (spatial c) (symbol c)]
  simp only [spatial_toLp,inner_smul_left,map_neg,conj_ofReal,neg_mul,
    mul_neg,neg_neg,mul_assoc]

/-- Fourier representation is a conclusion of the test equation.
It characterizes the solution for arbitrary square-integrable data. -/
theorem solution_iff (c : ℝ) (u : Space X) (ψ : ℝ → Space X) :
    ψ 0 = u ∧ PDE c ψ ↔ ∀ t, ⇑(𝓕 (ψ t) : Space X) =ᵐ[volume] fun ξ =>
      Multiplier.phase (frequency c ξ) t * 𝓕 u ξ := by
  rw [pde_iff_weak]
  exact Multiplier.weak_solution (Lp.fourierTransformₗᵢ X ℂ) (growth c).1.continuous.measurable u ψ

/-- Global well-posedness in L², with no smoothness assumption on u. -/
theorem free_schrodinger (c : ℝ) (u : Space X) :
    ∃! ψ : ℝ → Space X, ψ 0 = u ∧ PDE c ψ := by
  simp_rw [pde_iff_weak]
  exact (selfAdjoint_weak (self_adjoint c) u).1

/-- Conservation and the exact criterion for strong differentiability.
Both hold at every time, including zero. -/
theorem regularity {c : ℝ} {ψ : ℝ → Space X} (h : PDE c ψ) (t : ℝ) :
    ‖ψ t‖ = ‖ψ 0‖ ∧ (DifferentiableAt ℝ ψ t ↔
      MemLp (fun ξ => (frequency c ξ : ℂ) * 𝓕 (ψ 0) ξ) 2 volume) := by
  have s := (selfAdjoint_weak (self_adjoint c) (ψ 0)).2 ψ rfl ((pde_iff_weak c ψ).mp h) t
  exact ⟨s.1,s.2.trans (Multiplier.domain (Lp.fourierTransformₗᵢ X ℂ)
    (growth c).1.continuous.measurable (ψ 0))⟩

/-- Even the distance between two solutions is preserved. -/
theorem stability {c : ℝ} {ψ φ : ℝ → Space X} (h : PDE c ψ) (k : PDE c φ) (t : ℝ) :
    dist (ψ t) (φ t) = dist (ψ 0) (φ 0) := by
  have e (χ : ℝ → Space X) (hc : PDE c χ) : χ t = (evolution (growth c)).U t (χ 0) :=
    (weak_iff_orbit _ _).mp ((pde_iff_weak c χ).mp hc) t
  rw [e ψ h,e φ k,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm]

/-- For Schwartz data the strong time derivative agrees in L² with
the spatial Laplacian of the evolved Schwartz packet. -/
theorem packet_rate (c : ℝ) (f : 𝓢(X, ℂ)) (t : ℝ) :
    HasDerivAt (fun s => (packet (frequency c) f s).toLp 2 volume)
      ((I * c) • (Δ (packet (frequency c) f t)).toLp 2 volume) t := by
  let F := evolution (X := X) (growth c)
  let z : (Stone.generator F).domain :=
    ⟨f.toLp 2 volume,LinearPMap.mem_domain_of_mem_graph (laplace_graph c f)⟩
  have eq : Stone.generator F ⟨F.U t z.val,Stone.invariant F z t⟩ =
      (-(c : ℂ)) • (Δ (packet (frequency c) f t)).toLp 2 volume :=
    (Stone.generator F).mem_graph_snd_inj ((Stone.generator F).mem_graph _)
      (laplace_graph c _) (invariant (growth c) f t).symm
  rw [Stone.commute] at eq
  have d := Stone.schrodinger F z t
  rw [eq,smul_smul,neg_mul_neg] at d
  simp_rw [invariant (growth c) f]
  exact d

end
end Theory.SchrodingerMath.Free
