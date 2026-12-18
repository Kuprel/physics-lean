import math.HaagRigidity

/-!
# Time-slice generators and spacelike sampling for scalar rigidity

The test-space input is a span, with no choice of reduction for an
individual test. Both theories use the same finite tables of sample
points and weights. The integral identities follow by taking limits.
-/
namespace Theory
noncomputable section
open Filter Topology MeasureTheory TranslationSpectrum LocalVacuumCyclicity
  SpinFrame SpinStatistics HaagRigidity
open scoped InnerProductSpace

variable {T R Q : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup R] [Module ℝ R]
  [AddCommGroup Q] [Module ℝ Q] {m : ℝ}

namespace SliceReadings

structure Pulses (T R Q : Type*) [AddCommGroup T] [Module ℝ T]
    [AddCommGroup R] [Module ℝ R] [AddCommGroup Q] [Module ℝ Q] where
  embed : R →ₗ[ℝ] T
  box : R →ₗ[ℝ] T
  value : Q →ₗ[ℝ] T
  velocity : Q →ₗ[ℝ] T

def wave (P : Pulses T R Q) (m : ℝ) := P.box + m^2 • P.embed

def region : Set Four := {p | 0 < interval p}
def μ := (volume : Measure Four).restrict region

/-- A finite weighted array at each resolution. -/
structure Grid where
  size : ℕ → ℕ
  point : ∀ n, Fin (size n) → Four
  coeff : ∀ n, Fin (size n) → Four → ℂ
  spacelike : ∀ n i, point n i ∈ region
  finite : ∀ n i, Integrable (coeff n i) μ

def row (G : Grid) (f : Four → ℂ) (n : ℕ) (x : Four) :=
  ∑ i, G.coeff n i x * f (G.point n i)

def sample (G : Grid) (f : Four → ℂ) (n : ℕ) :=
  ∑ i, (∫ x, G.coeff n i x ∂μ) * f (G.point n i)

/-- A spanning union of three ranges gives a three-term decomposition.
No choice of a right inverse or of a decomposition for each test is needed. -/
theorem span_three_iff {K U V W Z : Type*} [Semiring K]
    [AddCommMonoid U] [Module K U] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] [AddCommMonoid Z] [Module K Z]
    (A : U →ₗ[K] Z) (B : V →ₗ[K] Z) (C : W →ₗ[K] Z) :
    Submodule.span K (Set.range A ∪ Set.range B ∪ Set.range C) = ⊤ ↔
      ∀ f : Z, ∃ g a b, f = A g + B a + C b := by
  constructor
  · intro h f
    have hx : f ∈ Submodule.span K
        (Set.range A ∪ Set.range B ∪ Set.range C) := by
      rw [show Submodule.span K _ = ⊤ from h]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with (⟨g,rfl⟩|⟨a,rfl⟩)|⟨b,rfl⟩
      · exact ⟨g,0,0,by simp⟩
      · exact ⟨0,a,0,by simp⟩
      · exact ⟨0,0,b,by simp⟩
    | zero => exact ⟨0,0,0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g,a,b,rfl⟩ := hx
      obtain ⟨k,c,d,rfl⟩ := hy
      exact ⟨g+k,a+c,b+d,by simp only [map_add]; ac_rfl⟩
    | smul c x _ hx =>
      obtain ⟨g,a,b,rfl⟩ := hx
      exact ⟨c • g,c • a,c • b,by simp [smul_add]⟩
  · intro decompose
    apply top_unique
    intro f _
    obtain ⟨g,a,b,rfl⟩ := decompose f
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨g,rfl⟩))
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨a,rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨b,rfl⟩)

/-- Build Cauchy data by a spanning test instead of a supplied reduction. -/
def ofSpan {P : Pulses T R Q}
    (h : Submodule.span ℝ (Set.range (wave P m) ∪ Set.range P.value ∪ Set.range P.velocity) = ⊤) :
    Cauchy T R Q m where
  embed := P.embed
  box := P.box
  value := P.value
  velocity := P.velocity
  reduce := (span_three_iff _ _ _).mp h

/-- The sampled sums converge to the integral, even when the sampled
values have no independently specified limit. -/
theorem tendsto_sample (G : Grid) (f : Four → ℂ)
    (resolved : ∀ᵐ x ∂μ, Tendsto (fun n => row G f n x) atTop (𝓝 (f x)))
    {b : Four → ℝ} (hb : Integrable b μ)
    (bd : ∀ n, ∀ᵐ x ∂μ, ‖row G f n x‖ ≤ b x) :
    Tendsto (sample G f) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hi (n i) := (G.finite n i).mul_const (f (G.point n i))
  have l : Tendsto (fun n => ∫ x, row G f n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun n =>
        (integrable_finsetSum _ (fun i _ => hi n i)).aestronglyMeasurable)
      (Eventually.of_forall bd) hb resolved
  apply l.congr'
  filter_upwards with n
  rw [show row G f n = fun x => ∑ i, G.coeff n i x * f (G.point n i) from rfl,
    integral_finsetSum _ (fun i _ => hi n i)]
  simp only [integral_mul_const,sample]
end SliceReadings
end
end Theory
