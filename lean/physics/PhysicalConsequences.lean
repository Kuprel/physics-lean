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

/-- Relayed influences. A link carries a controlled influence from its
source event to its target event, and each frame assigns every event a
time and a place. One speed bounds every finite chain of links in every
frame. Two events that influence each other have the same time and place
in every frame. Single links give back both laws (`forward_chains_iff`).
`no_loops` keeps the part that does not. -/
theorem forward_chains {Frame Event Link V : Type*} [NormedAddCommGroup V]
    (time : Frame → Event → ℝ) (place : Frame → Event → V) (source target : Link → Event)
    (forward : A21 fun i l => time i (target l) - time i (source l))
    (bound : A22 (fun i l => time i (target l) - time i (source l))
      fun i l => ‖place i (target l) - place i (source l)‖₊) :
    ∃ c : ℝ, 0 < c ∧ ∀ i a b,
      Relation.ReflTransGen (fun x y => ∃ l, source l = x ∧ target l = y) a b →
      ‖place i b - place i a‖ ≤ c * (time i b - time i a) ∧
      (Relation.ReflTransGen (fun x y => ∃ l, source l = x ∧ target l = y) b a →
        time i a = time i b ∧ place i a = place i b) := by
  obtain ⟨c,hc,cone⟩ := forward_cone _ _ forward bound
  have step (i : Frame) (x y : Event) (link : ∃ l, source l = x ∧ target l = y) :
      ‖place i y - place i x‖ ≤ c * (time i y - time i x) := by
    obtain ⟨l,rfl,rfl⟩ := link
    exact cone i l
  refine ⟨c,hc,fun i a b ab => ⟨chain_cone (time i) (place i) (step i) ab,fun ba => ?_⟩⟩
  exact cone_antisymm hc (chain_cone (time i) (place i) (step i) ab)
    (chain_cone (time i) (place i) (step i) ba)

/-- Each law alone allows two places to influence each other. Two links
join the same two events in opposite directions. -/
theorem loop_examples :
    let place : Unit → Bool → ℝ := fun _ b => if b then 1 else 0
    let joined := Relation.ReflTransGen fun x y : Bool => ∃ l : Bool, l = x ∧ (!l) = y
    joined false true ∧ joined true false ∧ place () false ≠ place () true ∧
    (∃ time : Unit → Bool → ℝ,
      A22 (fun i l => time i (!l) - time i l) (fun i l => ‖place i (!l) - place i l‖₊) ∧
        ¬ A21 fun i l => time i (!l) - time i l) ∧
    ∃ time : Unit → Bool → ℝ, A21 (fun i l => time i (!l) - time i l) ∧
      ¬ A22 (fun i l => time i (!l) - time i l) fun i l => ‖place i (!l) - place i l‖₊ := by
  intro place joined
  refine ⟨.single ⟨false,rfl,rfl⟩,.single ⟨true,rfl,rfl⟩,by norm_num [place],?_,?_⟩
  · refine ⟨place,⟨1,one_pos,fun i l => by simp [Real.norm_eq_abs]⟩,fun h => ?_⟩
    have back := h () true
    norm_num [place] at back
  · refine ⟨fun _ _ => 0,fun _ _ => by simp,?_⟩
    rintro ⟨c,_,h⟩
    have far := h () false
    norm_num [place] at far

/-- No loops of influence. In every frame, two events joined by chains of
links in both directions have the same time and place, so no closed chain
visits another time or place. Each law alone allows such a loop
(`loop_examples`), and neither law follows from this conclusion
(`loopless_examples`). -/
theorem no_loops {Frame Event Link V : Type*} [NormedAddCommGroup V]
    (time : Frame → Event → ℝ) (place : Frame → Event → V) (source target : Link → Event)
    (forward : A21 fun i l => time i (target l) - time i (source l))
    (bound : A22 (fun i l => time i (target l) - time i (source l))
      fun i l => ‖place i (target l) - place i (source l)‖₊) :
    ∀ i a b, Relation.ReflTransGen (fun x y => ∃ l, source l = x ∧ target l = y) a b →
      Relation.ReflTransGen (fun x y => ∃ l, source l = x ∧ target l = y) b a →
      time i a = time i b ∧ place i a = place i b := by
  obtain ⟨_,_,chains⟩ := forward_chains time place source target forward bound
  exact fun i a b ab => (chains i a b ab).2

/-- Neither law follows from the absence of loops. With a single link
from `false` to `true`, two events joined both ways are equal, so no time
and place assignment has a loop. The link can run backward in time within
a speed bound, or forward in time with lengths that no common speed
bounds. -/
theorem loopless_examples :
    let joined := Relation.ReflTransGen fun x y : Bool => ∃ _ : Unit, false = x ∧ true = y
    let late : ℕ → Bool → ℝ := fun _ b => if b then 1 else 0
    let early : ℕ → Bool → ℝ := fun _ b => if b then 0 else 1
    let far : ℕ → Bool → ℝ := fun i b => if b then i else 0
    (∀ a b, joined a b → joined b a → a = b) ∧
    (A22 (fun i (_ : Unit) => early i true - early i false)
        (fun i _ => ‖late i true - late i false‖₊) ∧
      ¬ A21 fun i (_ : Unit) => early i true - early i false) ∧
    A21 (fun i (_ : Unit) => late i true - late i false) ∧
      ¬ A22 (fun i (_ : Unit) => late i true - late i false)
        fun i _ => ‖far i true - far i false‖₊ := by
  intro joined late early far
  have stay : ∀ y, joined true y → y = true := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ link _ =>
      obtain ⟨_,_,hc⟩ := link
      exact hc.symm
  refine ⟨fun a b ab ba => ?_,⟨⟨1,one_pos,fun i _ => ?_⟩,fun h => ?_⟩,fun i _ => ?_,?_⟩
  · cases a <;> cases b
    · rfl
    · exact stay false ba
    · exact (stay false ab).symm
    · rfl
  · norm_num [late,early]
  · have back := h 0 ()
    norm_num [early] at back
  · norm_num [late]
  · rintro ⟨c,_,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt c
    have big := h n ()
    norm_num [late,far,Nat.abs_cast] at big
    linarith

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

/-- Single links recover both laws from the chain statement. -/
theorem forward_chains_iff {Frame Event Link V : Type*} [NormedAddCommGroup V]
    (time : Frame → Event → ℝ) (place : Frame → Event → V) (source target : Link → Event) :
    (A21 (fun i l => time i (target l) - time i (source l)) ∧
      A22 (fun i l => time i (target l) - time i (source l))
        fun i l => ‖place i (target l) - place i (source l)‖₊) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ i a b,
      Relation.ReflTransGen (fun x y => ∃ l, source l = x ∧ target l = y) a b →
      ‖place i b - place i a‖ ≤ c * (time i b - time i a) ∧
      (Relation.ReflTransGen (fun x y => ∃ l, source l = x ∧ target l = y) b a →
        time i a = time i b ∧ place i a = place i b) := by
  refine ⟨fun h => forward_chains time place source target h.1 h.2, ?_⟩
  rintro ⟨c,hc,chains⟩
  exact (forward_cone_iff _ _).mpr ⟨c,hc,fun i l => (chains i _ _ (.single ⟨l,rfl,rfl⟩)).1⟩

end
end Theory.PhysicalConsequences
