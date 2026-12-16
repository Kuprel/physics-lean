import FromAxioms.PhysicalSources
import FromAxioms.PhysicalInputs
import FromAxioms.PremiseLinks

/-! # What the propagation, spectrum and static experiments imply -/
namespace FromAxioms.PhysicalConsequences
open SourceNode Filter Set Topology
open scoped NNReal
noncomputable section

theorem forward_cone {Frame Link : Type*} (dt : Frame → Link → ℝ)
    (dist : Frame → Link → ℝ≥0) (forward : A20 dt) (bound : A21 dt dist) :
    ∃ c : ℝ, 0 < c ∧ ∀ i l, (dist i l : ℝ) ≤ c * dt i l := by
  obtain ⟨c,hc,h⟩ := bound
  exact ⟨c,hc,fun i l => by simpa only [abs_of_nonneg (forward i l)] using h i l⟩

/-- A lower bound need not be attained. -/
theorem energy_floor {G : Type*} (s : G → Set ℝ) (h : A22 s) (g : G) :
    ∃ e, PremiseLinks.EnergyFloor (s g) e := by
  obtain ⟨e,he⟩ := h g
  exact ⟨e, fun _ hx => he hx⟩

variable {Pair Screen : Type*} (T : StaticTest Pair Screen)

/-- A nonzero signal at every sufficiently large separation. -/
theorem signal (h : A25 T) : ∀ᶠ r in atTop, T.bare T.pair r ≠ 0 := by
  obtain ⟨n,_,c,hc,R,_,hR⟩ := h
  filter_upwards [eventually_gt_atTop R] with r hr
  intro hz
  exact hc.not_ge (by simpa only [hz,abs_zero,mul_zero] using hR r hr)

/-- The bound is uniform in the admissible screen. -/
theorem static_tail (attract : A23 T) (decay : A24 T) (power : A25 T) (shield : A26 T) :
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

/-- Explicit physical input. If the candidate channel decouples from
all species then it cannot produce this observed tail. -/
def StaticResponse : Prop :=
  (∀ i, g i = 0) → ∀ᶠ r in atTop, T.bare T.pair r = 0

theorem has_source (power : A25 T) (model : StaticResponse T g) : HasSource g := by
  by_contra h
  have h0 : ∀ i, g i = 0 := fun i => by
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨_,hne,he⟩ := ((signal T power).and (model h0)).exists
  exact hne he

def ConnectedSpecies (meet : ι → ι → Prop) : Prop :=
  ∀ i j, Relation.EqvGen meet i j

def CollisionTests (meet : ι → ι → Prop) : Prop :=
  ∀ i j, meet i j → Collision (g i) (g j)

theorem universal_from_signal (power : A25 T) (model : StaticResponse T g)
    (meet : ι → ι → Prop) (connected : ConnectedSpecies meet) (tests : CollisionTests g meet) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, g i = c :=
  universal_on_connected_species g (has_source T g power model) meet connected tests

end
end FromAxioms.PhysicalConsequences
