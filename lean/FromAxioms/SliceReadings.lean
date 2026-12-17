import FromAxioms.HaagRigidity

/-!
# Time-slice generators and spacelike sampling for scalar rigidity

The test-space input is a span, with no choice of reduction for an
individual test. Both theories use the same finite tables of sample
points and weights. The integral identities follow by taking limits.
-/
namespace FromAxioms
noncomputable section
open Filter Topology MeasureTheory TranslationSpectrum LocalVacuumCyclicity
  SpinFrame SpinStatistics HaagRigidity SourceNode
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

end SliceReadings
open SliceReadings

def SourceNode.A19.sliceSources (P : Pulses T R Q) (m : ℝ) : Prop :=
  Submodule.span ℝ (Set.range (wave P m) ∪ Set.range P.value ∪ Set.range P.velocity) = ⊤

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : Pulses T R Q}

structure SourceNode.A19.distantReading (G : Grid) (f : Four → ℂ) (y : ℂ) : Prop where
  limit : Tendsto (sample G f) atTop (𝓝 y)
  resolved : ∀ᵐ x ∂μ, Tendsto (fun n => row G f n x) atTop (𝓝 (f x))
  bound : ∃ b, Integrable b μ ∧ ∀ n, ∀ᵐ x ∂μ, ‖row G f n x‖ ≤ b x

namespace SliceReadings

theorem reduce (h : A19.sliceSources P m) (f : T) :
    ∃ g a b, f = wave P m g + P.value a + P.velocity b := by
  have hx : f ∈ Submodule.span ℝ
      (Set.range (wave P m) ∪ Set.range P.value ∪ Set.range P.velocity) := by
    rw [show Submodule.span ℝ _ = ⊤ from h]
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
    exact ⟨g+k,a+c,b+d,by simp only [map_add]; abel⟩
  | smul c x _ hx =>
    obtain ⟨g,a,b,rfl⟩ := hx
    exact ⟨c • g,c • a,c • b,by simp [smul_add]⟩

def cauchy (h : A19.sliceSources P m) : Cauchy T R Q m where
  embed := P.embed
  box := P.box
  value := P.value
  velocity := P.velocity
  reduce := reduce h

theorem integrate {G : Grid} {f : Four → ℂ} {y : ℂ} (h : A19.distantReading G f y) :
    y = ∫ x, f x ∂μ := by
  obtain ⟨b,hb,bd⟩ := h.bound
  have hi (n i) := (G.finite n i).mul_const (f (G.point n i))
  have l : Tendsto (fun n => ∫ x, row G f n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun n =>
        (integrable_finsetSum _ (fun i _ => hi n i)).aestronglyMeasurable)
      (Eventually.of_forall bd) hb h.resolved
  refine tendsto_nhds_unique h.limit (l.congr' ?_)
  filter_upwards with n
  rw [show row G f n = fun x => ∑ i, G.coeff n i x * f (G.point n i) from rfl,
    integral_finsetSum _ (fun i _ => hi n i)]
  simp only [integral_mul_const,sample]

variable (h : A19.sliceSources P m) {D : Data Four H} {L : Bool → StrongDual ℝ Four}
  {j : E →ₗᵢ[ℂ] H} {Ω : E} {Φ : T →ₗ[ℝ] Module.End ℂ E}
  {W : Four → ℂ} {radius : R → ℝ} {weight : R → ℝ → ℝ → Four → ℂ}
  {grid : R → ℝ → ℝ → Grid}

def readings (P : Pulses T R Q) (m : ℝ) (D : Data Four H) (L : Bool → StrongDual ℝ Four)
    (j : E →ₗᵢ[ℂ] H) (Ω : E) (Φ : T →ₗ[ℝ] Module.End ℂ E) (W : Four → ℂ)
    (radius : R → ℝ) (weight : R → ℝ → ℝ → Four → ℂ) (grid : R → ℝ → ℝ → Grid) : Prop :=
  ∀ g t u, radius g < margin t u →
    let v := j (Φ (wave P m g) Ω)
    A19.distantReading (grid g t u) (fun x => weight g t u x * W x)
      ⟪v,D.T (t • L true + u • L false) v⟫_ℂ

theorem far_pairing (r : readings P m D L j Ω Φ W radius weight grid) :
    FarPairing (cauchy h) D L j Ω Φ W radius weight :=
  fun g t u e => integrate (r g t u e)

variable [CompleteSpace H] {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] {Ω₀ : E₀}
  {probe : ℝ → ℕ → Q × Q}

include h in
theorem rigidity {J : Type*} (D₀ : Data Four H₀) (pos : Spectrum D L)
    (j₀ : E₀ →ₗᵢ[ℂ] H₀) (Φ₀ : T →ₗ[ℝ] Module.End ℂ E₀)
    (free : ∀ g, Φ₀ (wave P m g) = 0)
    (U : E ≃ₗᵢ[ℂ] E₀) (vac : U Ω = Ω₀)
    (equal : ∀ a x, U (Φ (P.value a) x) = Φ₀ (P.value a) (U x))
    (velocity : ∀ b x, U (Φ (P.velocity b) x) = Φ₀ (P.velocity b) (U x))
    (K : Kernel Ω (fun a => Φ (P.value a)) probe)
    (K₀ : Kernel Ω₀ (fun a => Φ₀ (P.value a)) probe)
    (test : readings P m D L j Ω Φ K.W radius weight grid)
    (test₀ : readings P m D₀ L j₀ Ω₀ Φ₀ K₀.W radius weight grid)
    (B : R → J → Module.End ℂ E)
    (cyclic : ∀ g, CyclicIsometry.Total (fun i => B g i Ω))
    (comm : ∀ g i, Commute (Φ (wave P m g)) (B g i))
    (hermitian : ∀ f x y, ⟪x,Φ f y⟫_ℂ = ⟪Φ f x,y⟫_ℂ) :
    (∀ g, Φ (wave P m g) = 0) ∧ ∀ f x, U (Φ f x) = Φ₀ f (U x) :=
  HaagRigidity.rigidity (cauchy h) D D₀ L pos j j₀ Φ Φ₀ free U vac equal velocity K K₀
    radius weight (far_pairing h test) (far_pairing h test₀) B cyclic comm hermitian

end SliceReadings
end
end FromAxioms
