import FromAxioms.ChannelReadings

/-!
# Momentum exchange and the species in a gravitational channel

A calibrated deflection constrains the two species on that link. It says
nothing about the relative strengths of two isolated groups. Keep the same
collision relation for the impulse measurements and the soft-emission tests.
-/
namespace FromAxioms
noncomputable section
open SourceNode PhysicalConsequences ChannelReadings Filter Set Topology
variable {ι : Type*} {meet : ι → ι → Prop}

namespace CollisionCell

open scoped Classical

/-- A finite record of signed transverse impulses. The amount is
subtracted at the first species and added at the second. -/
structure Run (ι : Type*) where
  n : ℕ
  left : Fin n → ι
  right : Fin n → ι
  amount : Fin n → ℝ

namespace Run

variable (r : Run ι)

/-- A zero entry is allowed for a slot with no transfer. -/
def allowed (meet : ι → ι → Prop) : Prop :=
  ∀ k, r.amount k ≠ 0 → meet (r.left k) (r.right k)

def active (a : ι) : Finset ι :=
  insert a ((Finset.univ.image r.left) ∪ (Finset.univ.image r.right))

/-- Final signed momentum per species after injecting one unit at a. -/
def out (a i : ι) : ℝ :=
  (if a = i then 1 else 0) +
    ∑ k, ((if r.right k = i then r.amount k else 0) -
      (if r.left k = i then r.amount k else 0))

/-- Any weight constant across each collision gives a conserved moment,
even with extra species in the readout and transfers of either sign. -/
theorem conserved (valid : r.allowed meet) (w : ι → ℝ)
    (same : ∀ i j, meet i j → w i = w j)
    {a : ι} {s : Finset ι} (big : r.active a ⊆ s) :
    ∑ i ∈ s, w i * r.out a i = w a := by
  have ha : a ∈ s := big (by simp [active])
  have hl (k : Fin r.n) : r.left k ∈ s :=
    big (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have hr (k : Fin r.n) : r.right k ∈ s :=
    big (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  simp only [out,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s := s) (t := Finset.univ)]
  have zero (k : Fin r.n) : ∑ i ∈ s, w i *
      ((if r.right k = i then r.amount k else 0) -
       (if r.left k = i then r.amount k else 0)) = 0 := by
    by_cases h : r.amount k = 0
    · simp [h]
    · simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,
        Finset.sum_ite_eq,hl k,hr k,if_true]
      rw [same _ _ (valid k h),sub_self]
  simp [zero,mul_ite,ha]

/-- An error bound on species momenta also bounds any signed readout
whose weights have magnitude at most one. -/
theorem estimate (valid : r.allowed meet) (w : ι → ℝ)
    (same : ∀ i j, meet i j → w i = w j) (hw : ∀ i, |w i| ≤ 1)
    {a : ι} {s : Finset ι} (big : r.active a ⊆ s) (v : ι → ℝ) :
    |w a - ∑ i ∈ s, w i * v i| ≤ ∑ i ∈ s, |r.out a i - v i| := by
  calc
    _ = |∑ i ∈ s, w i * (r.out a i - v i)| := by
      simp only [mul_sub,Finset.sum_sub_distrib,r.conserved valid w same big]
    _ ≤ ∑ i ∈ s, |w i * (r.out a i - v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw i)

end Run

/-- Two initial species outside one another's collision component
give final readings separated by at least two units in total absolute
difference. Only the finite set of active species is needed. -/
theorem separated {a b : ι} {r t : Run ι} (hr : r.allowed meet)
    (ht : t.allowed meet) (gap : ¬ Relation.EqvGen meet a b) :
    2 ≤ ∑ i ∈ r.active a ∪ t.active b, |r.out a i - t.out b i| := by
  let w (i : ι) : ℝ := if Relation.EqvGen meet a i then 1 else -1
  have same (i j : ι) (e : meet i j) : w i = w j := by
    have iff : Relation.EqvGen meet a i ↔ Relation.EqvGen meet a j :=
      ⟨fun h => .trans _ _ _ h (.rel _ _ e),
        fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ e))⟩
    simp only [w,iff]
  have hw (i) : |w i| ≤ 1 := by unfold w; split <;> norm_num
  have cmp := r.estimate hr w same hw (a := a)
    (Finset.subset_union_left (s₂ := t.active b)) (t.out b)
  rw [t.conserved ht w same Finset.subset_union_right] at cmp
  norm_num [w,gap,Relation.EqvGen.refl] at cmp
  exact cmp

/-- One experimental record lists the binary transfers and a separate
final readout of the transverse momenta, indexed by species. -/
structure Reading (ι : Type*) where
  run : Run ι
  final : ι → ℝ

end CollisionCell

open CollisionCell

/-- A19 for a closed collision cell. The family of attainable records
depends on the species receiving the unit impulse. Only recorded
nonzero transfers need a deflection test. The profile is common to all
inputs but neither a common time nor a finite species list is required. -/
structure SourceNode.A19.closedCell (meet : ι → ι → Prop)
    (cell : ι → Set (Reading ι)) : Prop where
  exchange : ∀ a, ∀ x ∈ cell a, x.run.allowed meet
  balance : ∀ a, ∀ x ∈ cell a, x.final = x.run.out a
  relaxation : ∃ v : ι → ℝ, ∀ a, ∀ ε : ℝ, 0 < ε → ∃ x ∈ cell a,
    ∀ s : Finset ι, ∑ i ∈ s, |x.final i - v i| < ε

namespace CollisionCell
open scoped Classical
variable {cell : ι → Set (Reading ι)}

/-- A total absolute error strictly below one unit per shot suffices.
For two isolated components the conserved signed moment separates
the two readings by at least two units. -/
theorem connected_collisions (h : A19.closedCell meet cell) :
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
    (power : A25 T) (shield : A26 T) (isolate : A26.isolation T g)
    (same : A19 p) (data : A19.collision g meet p) (cellTest : A19.closedCell meet cell) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, g i = c :=
  ChannelReadings.universal power shield isolate same data (connected_collisions cellTest)

section Three

/-- Species 0 and 2 exchange momentum only through species 1. -/
def neighbor (i j : Fin 3) : Prop := i ≠ j ∧ (i = 1 ∨ j = 1)

def sample (a : Fin 3) : Reading (Fin 3) where
  run := ⟨2,![0,1],![1,2],![(if a = 0 then 1 else 0) - 1/3,
    1/3 - (if a = 2 then 1 else 0)]⟩
  final := fun _ => 1/3

theorem three_cell : A19.closedCell neighbor (fun a => {sample a}) := by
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
    ¬ neighbor 0 2 ∧ A25 T ∧ A26 T ∧ A26.isolation T g ∧
    A19 p ∧ A19.collision g neighbor p ∧ A19.closedCell neighbor (fun a => {sample a}) := by
  obtain ⟨power,shield,_,_,_,compare⟩ := ChannelReadings.example_pair
  refine ⟨by unfold neighbor; decide,power,shield,?_,fun _ _ _ _ => rfl,⟨?_,?_⟩,three_cell⟩
  · filter_upwards with r
    refine ⟨{0},fun _ => r⁻¹ ^ 2,subset_closure ?_⟩
    exact ⟨(),trivial,by simp [PhotonSource.pair]⟩
  · intros
    norm_num
  · exact fun _ _ _ => compare false true (by decide)

end Three

section Separated

/-- Two disjoint pairs. Every species has a distinct collision partner. -/
def pairs (i j : Bool × Bool) : Prop := i.1 = j.1 ∧ i.2 ≠ j.2

def strength (i : Bool × Bool) : ℝ := if i.1 then 1 else 2

/-- An inverse-square static signal, isolation and every calibrated
link comparison coexist with two different nonzero couplings. -/
theorem separated_pairs :
    let T := PhotonSource.pair
    let p : Bool → (Bool × Bool) × (Bool × Bool) → ℝ → ℝ := fun _ _ _ => 1/2
    (A23 T ∧ A24 T ∧ A25 T ∧ A26 T) ∧ A26.isolation T strength ∧
    A19 p ∧ A19.collision strength pairs p ∧
    (∀ i, ∃ j, i ≠ j ∧ pairs i j) ∧ ¬ ConnectedSpecies pairs ∧
    ¬ ∃ c : ℝ, ∀ i, strength i = c := by
  refine ⟨PhotonSource.neutral_pair,?_,fun _ _ _ _ => rfl,⟨?_,?_⟩,?_,?_,?_⟩
  · filter_upwards with r
    refine ⟨{(true,false)},fun _ => r⁻¹ ^ 2,subset_closure ?_⟩
    exact ⟨(),trivial,by simp [PhotonSource.pair,strength]⟩
  · intros
    norm_num
  · intro i j link
    have eq : strength i = strength j := by simp [strength,link.1]
    refine ⟨2,2,1,Real.pi/2,0,by norm_num,by norm_num,one_ne_zero,by simp,?_⟩
    rw [difference (by norm_num : (0:ℝ) < 2) (by norm_num),eq]
    have hs : probeSlope (fun _ => 1/2) = fun _ => 0 := by funext t; simp [probeSlope]
    rw [hs]
    simp [factor,Forces.soft2]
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
end FromAxioms
