import FromAxioms.EnergyTests
import FromAxioms.GapResponse

/-!
# Work, inertia and a closed trial spectrum

The zero-frequency restoring force is linear. Compare the work along
the two sides of a rectangle in opposite orders. This tests even the
skew part, which is invisible to a diagonal energy measurement.
-/
namespace FromAxioms
noncomputable section
open Set SourceNode FiniteGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E →ₗ[ℝ] E} {W : E → ℝ} {F : ℝ → E → E}
  {I : Type*} {s : I → Set ℝ} {g : I} {vac : ℝ}

namespace WorkReadings

/-- Work on the segment from x to x+y is the displacement tested
against the sum of the endpoint forces in these energy units. -/
def conservative (B : E →ₗ[ℝ] E) (W : E → ℝ) : Prop :=
  ∀ x y, W (x+y) - W x = inner ℝ (B x + B (x+y)) y

theorem diagonal (work : conservative B W) (x : E) :
    W x - W 0 = inner ℝ (B x) x := by
  simpa only [zero_add,map_zero] using work 0 x

theorem symmetric (work : conservative B W) : B.IsSymmetric := by
  intro x y
  have a := work x y
  have b := work y x
  rw [add_comm y x] at b
  rw [map_add,inner_add_left,inner_add_left] at a
  rw [map_add,inner_add_left,inner_add_left] at b
  rw [real_inner_comm (B y) x]
  linarith [diagonal work x,diagonal work y]

/-- Test the change of force in every direction at squared frequency u. -/
def calibrated (B : E →ₗ[ℝ] E) (F : ℝ → E → E) : Prop :=
  (∀ x v, inner ℝ (F 0 x) v = inner ℝ (B x) v) ∧
    ∀ u, 0 ≤ u → ∀ x v,
      inner ℝ (F 0 x - F u x) v = u * inner ℝ x v

theorem kinetic (test : calibrated B F) {u : ℝ} (hu : 0 ≤ u) (x : E) :
    F u x = B x - u • x := by
  have e (v : E) : inner ℝ (F u x - (B x - u • x)) v = 0 := by
    have h := test.2 u hu x v
    rw [inner_sub_left,test.1] at h
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (e _))

/-- An arbitrarily accurate upper comparison suffices even when
the trial energy itself is outside the spectrum. -/
theorem threshold {S : Set ℝ} (closed : IsClosed S) (c : ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ e ∈ S, e ≤ c + ε) :
    ∃ e ∈ S, e ≤ c := by
  by_cases h : ∃ e ∈ S, e ≤ c
  · exact h
  push Not at h
  refine ⟨c,closed.closure_subset ?_,le_rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨e,he',bound⟩ := approx (ε/2) (half_pos he)
  refine ⟨e,he',?_⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (h e he'))]
  linarith

theorem trial (work : conservative B W) (closed : IsClosed (s g))
    (test : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ e ∈ s g, e ≤ vac + (W x - W 0) + ε)
    (x : E) : ∃ e ∈ s g, e ≤ vac + inner ℝ (B x) x := by
  rw [← diagonal work]
  exact threshold closed _ (test x)

theorem stable (floor : A22 s) (work : conservative B W) (closed : IsClosed (s g))
    (test : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ e ∈ s g, e ≤ vac + (W x - W 0) + ε) :
    Stable B := by
  exact EnergyTests.stable floor g vac B (symmetric work) (trial work closed test)

variable [FiniteDimensional ℝ E]

theorem equation_iff (h : Stable B) (test : calibrated B F)
    (x y : Massive B) {z : ℝ} (hz : 0 ≤ z) :
    F (z * ((sector B h).d/2)) y = x ↔ (sector B h).solves x z y := by
  rw [kinetic test (mul_nonneg hz (half_pos (sector B h).positive).le),sub_eq_iff_eq_add]
  unfold Gap.solves
  exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

theorem response (h : Stable B) (test : calibrated B F)
    (x : Massive B) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    let H := sector B h
    (∃! y : Massive B, F (z * (H.d/2)) y = x) ∧
    HasSum (fun n : ℕ => z^n • H.term x n) (H.response x z) ∧
    F (z * (H.d/2)) (H.response x z) = x := by
  dsimp only
  simp only [equation_iff h test _ _ hz.1]
  exact ⟨(sector B h).eliminate x hz, ((sector B h).converges x hz).hasSum,
    (sector B h).equation x hz⟩

end WorkReadings

/-- A work reading is a potential difference, and the restoring force
changes with squared frequency in the units of the inertial test. -/
def SourceNode.A19.work (B : E →ₗ[ℝ] E) (W : E → ℝ) (F : ℝ → E → E) : Prop :=
  WorkReadings.conservative B W ∧ WorkReadings.calibrated B F

/-- The same energy reference and closed spectrum are used for the
entire experiment. The tolerance can depend on the amplitude. -/
def SourceNode.A22.finiteTrials (s : I → Set ℝ) (g : I) (vac : ℝ) (W : E → ℝ) : Prop :=
  IsClosed (s g) ∧
  ∀ x, ∀ ε : ℝ, 0 < ε → ∃ e ∈ s g, e ≤ vac + (W x - W 0) + ε

namespace WorkReadings

theorem stable_quadratic_energy (floor : A22 s) (lab : A19.work B W F)
    (trials : A22.finiteTrials s g vac W) :
    Stable B ∧ (∀ x, ∃ e ∈ s g, e ≤ vac + inner ℝ (B x) x) ∧
    (∀ u, 0 ≤ u → ∀ x, F u x = B x - u • x) :=
  ⟨stable floor lab.1 trials.1 trials.2, trial lab.1 trials.1 trials.2,
    fun _ hu => kinetic lab.2 hu⟩

/-- In particular the unique measured solution, on removing the
zero modes, is the sum of the convergent series on the entire
interval from zero to half the gap in squared frequency. -/
theorem heavy_mass_expansion [FiniteDimensional ℝ E] (floor : A22 s)
    (lab : A19.work B W F) (trials : A22.finiteTrials s g vac W)
    (x : Massive B) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    let H := sector B (stable_quadratic_energy floor lab trials).1
    (∃! y : Massive B, F (z * (H.d/2)) y = x) ∧
    HasSum (fun n : ℕ => z^n • H.term x n) (H.response x z) ∧
    F (z * (H.d/2)) (H.response x z) = x :=
  response (stable_quadratic_energy floor lab trials).1 lab.2 x hz

end WorkReadings
end
end FromAxioms
