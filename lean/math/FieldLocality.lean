import math.PhysicalConsequences
import math.LocalPairs
import math.LabInterference

/-!
# Spacelike locality from binary field experiments

The locality condition compares readings before and after a controllable
change. It asks for a link only if the readings differ. A finite propagation speed bounds these
same links. Neither premise mentions a commutator or an exchange sign.
-/
namespace Theory
noncomputable section
open PremiseLinks LabInterference LocalPairs
open scoped NNReal

namespace FieldLocality

/-- The ports can stand for extended regions. The time and distance
entries for two ports bound the allowed endpoints of a link. The time entry bounds the size of the time
difference, whichever port comes first, so a link can run either way. Records compare a binary probability
with and without a local intervention, with no selection of outcomes at the sending port. -/
structure Experiment (Frame Site Link : Type*) where
  dt : Frame → Link → ℝ
  dist : Frame → Link → ℝ≥0
  elapsed : Frame → Site → Site → ℝ
  gap : Frame → Site → Site → ℝ≥0
  records : Site → Site → Set (ℝ × ℝ)

variable {Frame Site Link E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Local reversible operations on a common domain, possibly incomplete. -/
structure Controls (Site E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  gates : Site → Set (E ≃ₗ[ℂ] E)
  iso : ∀ p, ∀ U ∈ gates p, preserves U

def phase (V : E ≃ₗ[ℂ] E) (z : ℂ) (x : E) : ℝ :=
  (4 * ‖x‖^2)⁻¹ * ‖x + z • V x‖^2

theorem phase_bounds {V : E ≃ₗ[ℂ] E} (hv : preserves V) {z : ℂ}
    (hz : z = 1 ∨ z = Complex.I) {x : E} (hx : x ≠ 0) :
    phase V z x ∈ Set.Icc (0 : ℝ) 1 := by
  have hz' : ‖z‖ = 1 := by rcases hz with rfl | rfl <;> simp
  have h := norm_add_le x (z • V x)
  rw [norm_smul,hz',one_mul,lengths hv] at h
  have pos := norm_pos_iff.mpr hx
  unfold phase
  refine ⟨by positivity,?_⟩
  rw [inv_mul_le_iff₀ (by positivity : 0 < 4 * ‖x‖^2),mul_one]
  nlinarith [norm_nonneg (x + z • V x)]

variable (T : Experiment Frame Site Link) (K : Controls Site E)

def Connects (p q : Site) : Prop :=
  ∃ l, ∀ i, T.dt i l ≤ T.elapsed i p q ∧ T.gap i p q ≤ T.dist i l

/-- The ports are spacelike separated at the speed c in some frame. A single frame suffices. -/
def Outside (c : ℝ) (p q : Site) : Prop :=
  ∃ i, c * T.elapsed i p q < (T.gap i p q : ℝ)

/-- The remote phase experiment has a physical binary implementation.
Use the same yes test for the two settings on the left. -/
theorem read_phase {W : Type*} [AddCommGroup W] [Module ℝ W]
    {O : ModelOperations.Operations W} (D : Port O)
    {V : E ≃ₗ[ℂ] E} {x : E} {z : ℂ} (hv : preserves V)
    (hx : x ≠ 0) (hz : z = 1 ∨ z = Complex.I) :
    ∃ a ∈ O.states, D.C a = output x (z • V x) ∧ D.yes a = phase V z x := by
  have one : ‖z‖ = 1 := by rcases hz with rfl | rfl <;> simp
  obtain ⟨a,ha,h⟩ := realization D hx (show ‖z • V x‖ = ‖x‖ by
    rw [norm_smul,one,one_mul,lengths hv])
  exact ⟨a,ha,h,frequency D ha h⟩
end FieldLocality

open FieldLocality
variable {Frame Site Link E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Experiment Frame Site Link) (K : Controls Site E)

namespace FieldLocality

/-- A contrast in either component of a complex expectation can be
detected using a binary frequency. The factors of the input norm cancel. -/
theorem no_signal_of_phases {U V : E ≃ₗ[ℂ] E} (hu : preserves U) (hv : preserves V)
    (same : ∀ x : E, x ≠ 0 → ∀ z : ℂ, z = 1 ∨ z = Complex.I →
      phase V z (U x) = phase V z x) : NoSignal U V.toLinearMap := by
  intro x
  by_cases h : x = 0
  · simp [h]
  have component (z : ℂ) (hz : z = 1 ∨ z = Complex.I) :
      (z * inner ℂ (U x) (V (U x))).re = (z * inner ℂ x (V x)).re := by
    have norm : ‖z‖ = 1 := by rcases hz with rfl | rfl <;> simp
    have e := same x h z hz
    rw [phase,phase,lengths hu] at e
    have hp := norm_pos_iff.mpr h
    have k := mul_left_cancel₀ (by positivity : (4 * ‖x‖^2)⁻¹ ≠ 0) e
    simp only [norm_add_sq (𝕜 := ℂ),inner_smul_right,norm_smul,norm,
      one_mul,lengths hv,lengths hu,RCLike.re_to_complex] at k
    linarith
  change inner ℂ (U x) (V (U x)) = inner ℂ x (V x)
  apply Complex.ext
  · simpa using component 1 (Or.inl rfl)
  · simpa only [Complex.I_mul_re,neg_inj] using component Complex.I (Or.inr rfl)

def Observables (p : Site) (A : Module.End ℂ E) : Prop :=
  generates ((fun U : E ≃ₗ[ℂ] E => U.toLinearMap) '' K.gates p) A

/-- No choice of a finite Kraus rank or a tensor decomposition of the
Hilbert space is required. The sum includes every outcome. -/
def Complete {ι : Type*} (L : ι → Module.End ℂ E) : Prop :=
  ∀ x y, HasSum (fun i => inner ℂ (L i x) (L i y)) (inner ℂ x y)

theorem unchanged {ι : Type*} (L : ι → Module.End ℂ E) (h : Complete L)
    (B : Module.End ℂ E) (comm : ∀ i, L i * B = B * L i) (x y : E) :
    HasSum (fun i => inner ℂ (L i x) (B (L i y))) (inner ℂ x (B y)) := by
  have eq (i) : L i (B y) = B (L i y) := LinearMap.congr_fun (comm i) y
  simpa only [eq] using h x (B y)

/-- Consequences for one ordered pair of regions. The adjoint in the
weak-limit argument only needs to act on the common field domain. -/
structure Local (p q : Site) : Prop where
  binary : ∀ r ∈ T.records p q, r.1 = r.2
  fringe : ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, ∀ x : E, x ≠ 0 →
    ∀ z : ℂ, z = 1 ∨ z = Complex.I → phase V z (U x) = phase V z x
  steady : ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, NoSignal U V.toLinearMap
  commute : ∀ A B C : Module.End ℂ E, Observables K p A → Observables K q B →
    (∀ u v, inner ℂ u (B v) = inner ℂ (C u) v) → A * B = B * A

/-- Unconditioned local operations preserve every remote matrix element. -/
theorem Local.marginal {T : Experiment Frame Site Link} {K : Controls Site E} {p q : Site}
    (loc : Local T K p q) {ι : Type*} (L : ι → Module.End ℂ E)
    (hl : ∀ i, Observables K p (L i)) (h : Complete L)
    (B C : Module.End ℂ E) (hb : Observables K q B)
    (adj : ∀ u v, inner ℂ u (B v) = inner ℂ (C u) v) (x y : E) :
    HasSum (fun i => inner ℂ (L i x) (B (L i y))) (inner ℂ x (B y)) :=
  unchanged L h B (fun i => loc.commute _ _ _ (hl i) hb adj) x y

section Algebras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Site → Type*} [∀ p, CStarAlgebra (A p)]
    (ρ : ∀ p, A p →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- A local algebra's unitary group acts on the same Hilbert space as
the other regions. No tensor factorization is imposed. -/
def act (p : Site) (u : unitary (A p)) : H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ⟨ρ p u, by
    have h := Unitary.mem_iff.mp u.2
    exact Unitary.mem_iff.mpr ⟨by rw [← map_star, ← map_mul, h.1, map_one],
      by rw [← map_star, ← map_mul, h.2, map_one]⟩⟩

def controls : Controls Site H where
  gates p := Set.range fun u => (act ρ p u).toLinearEquiv
  iso p U h := by
    obtain ⟨u,rfl⟩ := h
    exact (act ρ p u).inner_map_map

/-- Generation is a consequence of the complex span theorem for
unitaries, for every represented unital C*-algebra. -/
theorem generates_algebra (p : Site) (a : A p) :
    Observables (controls ρ) p (ρ p a).toLinearMap := by
  refine ⟨fun _ => (ρ p a).toLinearMap,fun _ => ?_,fun _ _ => tendsto_const_nhds⟩
  have ha : a ∈ Submodule.span ℂ (unitary (A p) : Set (A p)) := by
    rw [CStarAlgebra.span_unitary]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    exact ⟨(act ρ p ⟨x,hx⟩).toLinearEquiv,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx
end Algebras
end FieldLocality
end
end Theory
