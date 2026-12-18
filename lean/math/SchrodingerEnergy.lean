import math.SchrodingerPDE
import math.SchrodingerStationary

/-!
# The strong spatial Schrödinger equation and energy conservation

Describe the Laplacian on its maximal Fourier domain and add a real
bounded potential in position coordinates. For stationary potentials
the resulting operator is self-adjoint and its domain is invariant.
The equation for the strong derivative is in L², including for
discontinuous potentials.
-/
namespace Theory.SchrodingerMath.Potential
noncomputable section
open Complex MeasureTheory FourierTransform SchwartzMap Interaction
open Theory.SchrodingerMath.Fourier
open scoped InnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {c : ℝ} {v : X → ℝ} {V : ℝ → X → ℝ} {ψ : ℝ → Space X}

/-- The free part is specified in frequency space. The potential
multiplies the state in position space. Both equations are a.e. -/
def Acts (c : ℝ) (v : X → ℝ) (u y : Space X) : Prop :=
  ∃ z : Space X, (⇑(𝓕 z : Space X) =ᵐ[volume] fun ξ =>
    (Free.frequency c ξ : ℂ) * 𝓕 u ξ) ∧
    ⇑y =ᵐ[volume] fun x => z x + (v x : ℂ) * u x

def Domain (c : ℝ) (u : Space X) : Prop :=
  MemLp (fun ξ => (Free.frequency c ξ : ℂ) * 𝓕 u ξ) 2 volume

def hamiltonian (c : ℝ) (h : Bounded volume v) :=
  addBounded (Free.hamiltonian c) (mult h)

theorem self_adjoint (c : ℝ) (h : Bounded volume v) :
    IsSelfAdjoint (hamiltonian c h) :=
  bounded_perturbation (Free.self_adjoint c) (mult_symm h)

theorem domain (c : ℝ) (u : Space X) :
    u ∈ (Free.hamiltonian c).domain ↔ Domain c u :=
  Multiplier.domain (Lp.fourierTransformₗᵢ X ℂ) (Free.growth c).1.continuous.measurable u

theorem graph (c : ℝ) (h : Bounded volume v) (u y : Space X) :
    (u,y) ∈ (hamiltonian c h).graph ↔ Acts c v u y := by
  rw [hamiltonian,add_graph]
  have free (z : Space X) : (u,z) ∈ (Free.hamiltonian c).graph ↔
      ⇑(𝓕 z : Space X) =ᵐ[volume] fun ξ => (Free.frequency c ξ : ℂ) * 𝓕 u ξ :=
    Multiplier.graph (Lp.fourierTransformₗᵢ X ℂ) (Free.growth c).1.continuous.measurable u z
  constructor
  · intro p
    refine ⟨_,(free _).mp p,?_⟩
    filter_upwards [Lp.coeFn_sub y (mult h u),mult_ae h u] with x a b
    rw [a,Pi.sub_apply,b,sub_add_cancel]
  · rintro ⟨z,hz,he⟩
    have eq : y - mult h u = z := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub y (mult h u),mult_ae h u,he] with x a b d
      rw [a,Pi.sub_apply,b,d,add_sub_cancel_right]
    rw [eq]
    exact (free _).mpr hz

/-- At each time, the strong time derivative exists exactly on this
Fourier domain. This assertion allows time dependence. -/
theorem differentiable (h : Admissible volume V) (p : PDE c V ψ) (t : ℝ) :
    DifferentiableAt ℝ ψ t ↔ Domain c (ψ t) :=
  (Interaction.differentiable_iff _ (free_tests c) (regular h)
    ((pde_iff c h ψ).mp p) t).trans (domain c _)

theorem rate (h : Admissible volume V) (p : PDE c V ψ) (t : ℝ) (y : Space X) :
    HasDerivAt ψ (-I • y) t ↔ Acts c (V t) (ψ t) y := by
  rw [← graph _ (h.slice t),hamiltonian,add_graph]
  have d := Interaction.rate_iff _ (free_tests c) (regular h)
    ((pde_iff c h ψ).mp p) t (y - operator h t (ψ t))
  rw [sub_add_cancel] at d
  exact d

/-- In particular the weak equation determines the spatial action
directly as i times the strong derivative wherever the latter exists. -/
theorem equation (h : Admissible volume V) (p : PDE c V ψ) (t : ℝ)
    (d : Domain c (ψ t)) : Acts c (V t) (ψ t) (I • deriv ψ t) := by
  apply (rate h p t _).mp
  rw [smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]
  exact ((differentiable h p t).mpr d).hasDerivAt

theorem constant_operator (h : Bounded volume v) : operator h.constant = fun _ => mult h := by
  funext t
  unfold operator
  congr

theorem stationary_weak (h : Bounded volume v) :
    PDE c (fun _ => v) ψ ↔ Weak (hamiltonian c h) ψ := by
  rw [pde_iff c h.constant,constant_operator h,hamiltonian,Free.hamiltonian]
  exact stationary_iff (ψ := ψ) _ (mult_symm h) (free_tests c)

/-- In the stationary case every member of an orbit is in the domain,
or no member is. -/
theorem stationary_regularity (h : Bounded volume v) (p : PDE c (fun _ => v) ψ) (t : ℝ) :
    (DifferentiableAt ℝ ψ t ↔ Domain c (ψ 0)) ∧ (Domain c (ψ t) ↔ Domain c (ψ 0)) := by
  have test := (pde_iff c h.constant ψ).mp p
  rw [constant_operator h] at test
  have d : DifferentiableAt ℝ ψ t ↔ Domain c (ψ 0) :=
    (stationary_domain _ (mult_symm h) (free_tests c) test t).trans
      (domain c _)
  exact ⟨d,(differentiable h.constant p t).symm.trans d⟩

/-- On the domain the full complex energy matrix element and the norm
of the Hamiltonian applied to the state are both conserved. -/
theorem energy_conservation (h : Bounded volume v) (p : PDE c (fun _ => v) ψ)
    {y : Space X} (hy : Acts c v (ψ 0) y) (t : ℝ) :
    ∃ z, Acts c v (ψ t) z ∧ ⟪ψ t,z⟫_ℂ = ⟪ψ 0,y⟫_ℂ ∧ ‖z‖ = ‖y‖ := by
  simp_rw [← graph c h]
  have test := (pde_iff c h.constant ψ).mp p
  rw [constant_operator h] at test
  exact energy _ (mult_symm h) (free_tests c) test ((graph c h _ _).mpr hy) t

/-- No test identities or continuity hypotheses are built into the
strong equation. -/
def StrongPDE (c : ℝ) (V : ℝ → X → ℝ) (ψ : ℝ → Space X) : Prop :=
  ∀ t, ∃ y, Acts c (V t) (ψ t) y ∧ HasDerivAt ψ (-I • y) t

theorem strong_implies (h : Admissible volume V) (p : StrongPDE c V ψ) :
    PDE c V ψ := by
  rw [pde_iff c h,full_tests _ (free_tests c) (regular h)]
  constructor
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨_,_,d⟩ := p t
    exact d.continuousAt
  intro x t
  obtain ⟨y,hy,d⟩ := p t
  rw [← graph _ (h.slice t),hamiltonian,add_graph,LinearPMap.mem_graph_iff] at hy
  obtain ⟨z,hz,he⟩ := hy
  change z.val = ψ t at hz
  change Free.hamiltonian c z = y - operator h t (ψ t) at he
  have eq : ⟪Free.hamiltonian c x,ψ t⟫_ℂ = ⟪x.val,y - operator h t (ψ t)⟫_ℂ := by
    rw [← he,← hz]
    exact Stone.symmetric _ x z
  apply ((hasDerivAt_const t x.val).inner ℂ d).congr_deriv
  change _ = -I * (⟪Free.hamiltonian c x,ψ t⟫_ℂ + _)
  rw [eq,inner_sub_right,sub_add_cancel,inner_zero_left,add_zero,inner_smul_right]

theorem strong_schrodinger (c : ℝ) (h : Bounded volume v) (u : Space X) (du : Domain c u) :
    ∃! ψ : ℝ → Space X, ψ 0 = u ∧ StrongPDE c (fun _ => v) ψ := by
  obtain ⟨ψ,⟨hz,p⟩,uniq⟩ := schrodinger c h.constant 0 u
  refine ⟨ψ,⟨hz,fun t => ?_⟩,fun φ q => uniq φ ⟨q.1,strong_implies h.constant q.2⟩⟩
  have dt := (stationary_regularity h p t).2.mpr (hz.symm ▸ du)
  have act := equation h.constant p t dt
  exact ⟨_,act,(rate h.constant p t _).mpr act⟩

end
end Theory.SchrodingerMath.Potential
