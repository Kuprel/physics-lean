import math.CollisionCell
import physics.Axioms
import physics.ExperimentalConditions
import physics.ChannelReadings

open Theory.StaticExperiments

namespace Theory
noncomputable section
open Axioms ExperimentalConditions PhysicalConsequences ChannelReadings Filter Set Topology
variable {ι : Type*} {meet : ι → ι → Prop}

open CollisionCell

namespace CollisionCell
open scoped Classical
variable {cell : ι → Set (Reading ι)}

/-- A total absolute error strictly below one unit per shot suffices.
For two isolated components the conserved signed moment separates
the two readings by at least two units. -/
theorem connected_collisions (h : ClosedCell meet cell) :
    ConnectedSpecies meet := by
  obtain ⟨v,approx⟩ := h.relaxation
  intro a b
  obtain ⟨x,hx,ex⟩ := approx a 1 one_pos
  obtain ⟨y,hy,ey⟩ := approx b 1 one_pos
  by_contra gap
  have bound := separated (h.exchange _ _ hx) (h.exchange _ _ hy) gap
  rw [← h.balance _ _ hx,← h.balance _ _ hy] at bound
  let s := x.run.active a ∪ y.run.active b
  have small : ∑ i ∈ s, |x.final i - y.final i| < 2 := by
    calc
      _ ≤ ∑ i ∈ s, (|x.final i - v i| + |y.final i - v i|) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_sub_comm (y.final i)]
        exact abs_sub_le _ _ _
      _ < 2 := by rw [Finset.sum_add_distrib]; linarith [ex s,ey s]
  exact small.not_ge bound

/-- The same links used for impulse exchange are tested for spin-two
emission. No connectedness or coupling equality is a premise. -/
theorem universal {P S : Type*} {T : StaticTest P S} {g : ι → ℝ}
    {p : Bool → ι × ι → ℝ → ℝ}
    (power : E3 T) (shield : E4 T) (isolate : E15 T g)
    (same : A22 p) (data : E16 g meet p) (cellTest : ClosedCell meet cell) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, g i = c :=
  ChannelReadings.universal power shield isolate same data (connected_collisions cellTest)

section Three

theorem three_cell : ClosedCell neighbor (fun a => {sample a}) := by
  constructor
  · rintro a x (rfl : x = sample a) k _
    have links : ∀ j : Fin 2, neighbor (![0,1] j) (![1,2] j) := by unfold neighbor; decide
    exact links k
  · rintro a x (rfl : x = sample a)
    funext i
    unfold sample Run.out
    dsimp only
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    fin_cases a <;> fin_cases i <;> norm_num [Fin.ext_iff]
  · refine ⟨fun _ => 1/3,fun a ε he => ⟨sample a,rfl,?_⟩⟩
    intro s
    simpa [sample] using he

/-- The static experiment, deflection tests and common impulse profile
can all hold even without a direct collision of the two endpoints. -/
theorem three_species :
    let g : Fin 3 → ℝ := fun _ => 1
    let p : Bool → Fin 3 × Fin 3 → ℝ → ℝ := fun _ _ _ => 1/2
    let T := PhotonSource.pair
    ¬ neighbor 0 2 ∧ E3 T ∧ E4 T ∧ E15 T g ∧
    A22 p ∧ E16 g neighbor p ∧ ClosedCell neighbor (fun a => {sample a}) := by
  obtain ⟨power,shield,_,_,compare⟩ := ChannelReadings.example_pair
  refine ⟨by unfold neighbor; decide,power,shield,?_,fun _ _ _ _ => rfl,?_,three_cell⟩
  · filter_upwards with r
    refine ⟨{0},fun _ => r⁻¹ ^ 2,subset_closure ?_⟩
    exact ⟨(),trivial,by simp [PhotonSource.pair]⟩
  · exact fun _ _ _ => compare false true (by decide)
end Three

section Separated

/-- An inverse-square static signal, isolation and every calibrated
link comparison coexist with two different nonzero couplings. -/
theorem separated_pairs :
    let T := PhotonSource.pair
    let p : Bool → (Bool × Bool) × (Bool × Bool) → ℝ → ℝ := fun _ _ _ => 1/2
    (E1 T ∧ E2 T ∧ E3 T ∧ E4 T) ∧ E15 T strength ∧
    A22 p ∧ E16 strength pairs p ∧
    (∀ i, ∃ j, i ≠ j ∧ pairs i j) ∧ ¬ ConnectedSpecies pairs ∧
    ¬ ∃ c : ℝ, ∀ i, strength i = c := by
  refine ⟨PhotonSource.neutral_pair,?_,fun _ _ _ _ => rfl,?_,?_,?_,?_⟩
  · filter_upwards with r
    refine ⟨{(true,false)},fun _ => r⁻¹ ^ 2,subset_closure ?_⟩
    exact ⟨(),trivial,by simp [PhotonSource.pair,strength]⟩
  · intro i j link
    have eq : strength i = strength j := by simp [strength,link.1]
    exact (contrast_same_iff _ _ (fun _ => 1/2)).mpr eq
  · rintro ⟨a,b⟩
    exact ⟨(a,!b),by cases b <;> simp [pairs]⟩
  · intro h
    have eq := (ScatteringSources.connected_iff pairs).mp h (fun i => i.1 = true)
      (fun _ _ e => by rw [e.1]) (true,false) (false,false)
    exact Bool.false_ne_true (eq.mp rfl)
  · rintro ⟨c,h⟩
    have eq := (h (true,false)).trans (h (false,false)).symm
    norm_num [strength] at eq
end Separated
end CollisionCell
end
end Theory
