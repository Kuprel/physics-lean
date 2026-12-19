import physics.ExperimentalConditions
import math.PhysicalConsequences
import math.SpectralBounds
import physics.Axioms

open Theory.StaticExperiments

namespace Theory.PhysicalConsequences
open Axioms ExperimentalConditions Filter Set Topology
open scoped NNReal
noncomputable section

theorem forward_cone {Frame Link : Type*} (dt : Frame → Link → ℝ)
    (dist : Frame → Link → ℝ≥0) (forward : A21 dt) (bound : A22 dt dist) :
    ∃ c : ℝ, 0 < c ∧ ∀ i l, (dist i l : ℝ) ≤ c * dt i l := by
  obtain ⟨c,hc,h⟩ := bound
  exact ⟨c,hc,fun i l => by simpa only [abs_of_nonneg (forward i l)] using h i l⟩

/-- The generator has a sharp spectral floor. For a nonempty closed
spectrum the floor is a spectral value, with no claim of an eigenvector. -/
theorem energy_floor {G : Type*} (s : G → Set ℝ) (h : A24 s) (g : G) :
    let e := sInf (s g)
    PremiseLinks.EnergyFloor (s g) e ∧ ((s g).Nonempty →
      IsGLB (s g) e ∧ (∀ ε : ℝ, 0 < ε → ∃ x ∈ s g, x < e + ε) ∧
        (IsClosed (s g) → IsLeast (s g) e)) :=
  sharp_edge (h g)

variable {Pair Screen : Type*} (T : StaticTest Pair Screen)

/-- A nonzero signal at every sufficiently large separation. -/
theorem signal (h : E3 T) : ∀ᶠ r in atTop, T.bare T.pair r ≠ 0 := by
  obtain ⟨n,_,c,hc,R,_,hR⟩ := h
  filter_upwards [eventually_gt_atTop R] with r hr
  intro hz
  exact hc.not_ge (by simpa only [hz,abs_zero,mul_zero] using hR r hr)

/-- The bound is uniform in the admissible screen. -/
theorem static_tail (attract : E1 T) (decay : E2 T) (power : E3 T) (shield : E4 T) :
    Tendsto (T.bare T.pair) atTop (𝓝 0) ∧ ∃ η : ℝ, 0 < η ∧
      ∀ᶠ r in atTop, 0 < T.bare T.pair r ∧ ∀ b, T.admissible T.pair b r →
        η * T.bare T.pair r ≤ T.screened T.pair b r := by
  obtain ⟨η,hη,lower⟩ := shield
  refine ⟨decay,η,hη,?_⟩
  filter_upwards [signal T power, eventually_gt_atTop (clearance T)] with r hr large
  have pos := lt_of_le_of_ne (attract r large) (Ne.symm hr)
  refine ⟨pos,fun b hb => le_of_mul_le_mul_left ?_ pos⟩
  calc
    _ = η * T.bare T.pair r ^ 2 := by ring
    _ ≤ _ := lower b r large hb

open PhysicalInputs
variable {ι : Type*} (g : ι → ℝ)

theorem has_source (power : E3 T) (model : StaticResponse T g) : HasSource g := by
  by_contra h
  have h0 : ∀ i, g i = 0 := fun i => by
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨_,hne,he⟩ := ((signal T power).and (model h0)).exists
  exact hne he

theorem universal_from_signal (power : E3 T) (model : StaticResponse T g)
    (meet : ι → ι → Prop) (connected : ConnectedSpecies meet) (tests : CollisionTests g meet) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, g i = c :=
  universal_on_connected_species g (has_source T g power model) meet connected tests

/-- The signed bound already forces nonnegative elapsed times. -/
theorem forward_cone_iff {Frame Link : Type*} (dt : Frame → Link → ℝ)
    (dist : Frame → Link → ℝ≥0) :
    (A21 dt ∧ A22 dt dist) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i l, (dist i l : ℝ) ≤ c * dt i l := by
  refine ⟨fun h => forward_cone dt dist h.1 h.2, ?_⟩
  rintro ⟨c,hc,h⟩
  have forward : A21 dt := fun i l =>
    nonneg_of_mul_nonneg_right ((dist i l).coe_nonneg.trans (h i l)) hc
  exact ⟨forward,c,hc,fun i l => by rw [abs_of_nonneg (forward i l)]; exact h i l⟩

end
end Theory.PhysicalConsequences
