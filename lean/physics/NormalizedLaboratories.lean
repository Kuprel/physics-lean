import math.NormalizedTables
import math.BinaryRecords
import math.WeightedConsequences
import physics.OperationConditions
import physics.StateFromTests
import math.CalibratedTables

/-!
# Weighted laboratory laws from normalized experiments

The table is calibrated only on the joint yes–yes events of actual
experiments. Marginals follow from the certain outcomes. One common
finite list of reference-bit tests is enough for separation at every
positive size. The unused zero-size space can be trivial.
-/
namespace Theory.FiniteData
open Set StateCount QuantumTheory Products Apart Axioms ConicReadings
noncomputable section

variable {F : ℕ → System.{0}} {O : Family F} {d : FiniteData F} {a b : ℕ}

/-- Conditioning on the named event only. In a calibrated binary
record, the complementary row can be recovered from this one. -/
def accepted {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U) : Prop :=
  ∀ z e, 0 < E.read (E.left z) e →
    A10 E.bit (E.read (E.left z) e) (E.both z e)

namespace Trial
variable (t : Trial O d a b) (baseLaw : WeightedPreparations O d)
  (binary : ∀ n, BinaryTests (O n) (d.total n))

include t baseLaw binary in
theorem both_outcomes (condition : accepted t.E) : ConditionalStates t.E := by
  intro z e
  refine ⟨condition z e,?_⟩
  intro low
  let no : (O a).effects := ⟨_,(binary a).2 e.val e.property⟩
  obtain ⟨pr,row⟩ := t.complement_row (binary a).1 (baseLaw.unit a) z e no.property
  have mass : t.E.read (t.E.left z) no = 1 - t.E.read (t.E.left z) e := pr
  obtain ⟨x,hx⟩ := condition z no (by rw [mass]; exact sub_pos.mpr low)
  refine ⟨x,fun f => ?_⟩
  have h := hx f
  rw [mass] at h
  exact (row f).symm.trans h

include t baseLaw binary in
theorem joint_injective (h9 : A11 t.E) :
    InjOn (d.table a b) (F (a*b)).cone := by
  have inj : InjOn (d.table a b) (base (weight O d baseLaw (a*b))) := by
    intro x hx y hy eq
    let u : (O (a*b)).states := ⟨x,(baseLaw (a*b)).2.1.symm ▸ hx⟩
    let v : (O (a*b)).states := ⟨y,(baseLaw (a*b)).2.1.symm ▸ hy⟩
    obtain ⟨l,r,j⟩ := t.equal_readings (binary a).1 (binary b).1
      (baseLaw.unit a) (baseLaw.unit b) (z := u) (w := v) eq
    exact congrArg Subtype.val (h9 u v l r j)
  intro x hx y hy eq
  apply recover (weight O d baseLaw (a*b)) (d.table a b) inj hx hy _ eq
  change d.total (a*b) x = d.total (a*b) y
  rw [← t.total baseLaw binary,← t.total baseLaw binary,eq]

include t baseLaw binary in
theorem condition_left (h5 : accepted t.E)
    {z : (F (a*b)).Space} (hz : z ∈ (F (a*b)).cone)
    {e : Module.Dual ℝ (F a).Space} (he : e ∈ (O a).effects)
    (pos : 0 < d.total b (forward d b e z)) :
    ∃ v ∈ (O b).states, ∀ f ∈ (O b).effects,
      f (forward d b e z) / d.total b (forward d b e z) = f v := by
  apply ConicReadings.condition (weight O d baseLaw (a*b)) (forward d b e) (d.total b) _ hz pos
  intro x hx hp
  let u : (O (a*b)).states := ⟨x,(baseLaw (a*b)).2.1.symm ▸ hx⟩
  let E : (O a).effects := ⟨_,he⟩
  have p : d.total b (forward d b e x) = t.E.read (t.E.left u) E :=
    (t.marginal_left (binary b).1 (baseLaw.unit b) u E).trans (t.first _ E).symm
  obtain ⟨v,hv⟩ := h5 u E (hp.trans_eq p)
  refine ⟨v.val,v.property,fun f hf => ?_⟩
  exact (t.joint u E ⟨f,hf⟩).symm.trans
    ((hv ⟨f,hf⟩).trans (congrArg₂ (· * ·) p.symm (t.second _ _)))

include t baseLaw binary in
theorem condition_right (h5 : accepted (WeightedTables.swap t.E))
    {z : (F (a*b)).Space} (hz : z ∈ (F (a*b)).cone)
    {f : Module.Dual ℝ (F b).Space} (hf : f ∈ (O b).effects)
    (pos : 0 < d.total a (backward d a f z)) :
    ∃ v ∈ (O a).states, ∀ e ∈ (O a).effects,
      e (backward d a f z) / d.total a (backward d a f z) = e v := by
  apply ConicReadings.condition (weight O d baseLaw (a*b)) (backward d a f) (d.total a) _ hz pos
  intro x hx hp
  let u : (O (a*b)).states := ⟨x,(baseLaw (a*b)).2.1.symm ▸ hx⟩
  let T : (O b).effects := ⟨_,hf⟩
  have p : d.total a (backward d a f x) = t.E.bit (t.E.right u) T :=
    (t.marginal_right (binary a).1 (baseLaw.unit a) u T).trans (t.second _ T).symm
  obtain ⟨v,hv⟩ := h5 u T (hp.trans_eq p)
  refine ⟨v.val,v.property,fun e he => ?_⟩
  exact (t.joint_reverse u ⟨e,he⟩ T).symm.trans
    ((hv ⟨e,he⟩).trans (congrArg₂ (· * ·) p.symm (t.first _ _)))

end Trial

/-- A presentation using normalized measurements. Only the bit paired with
itself is asked for a determining list and sequential closure. -/
structure Normalized (O : Family F) (d : FiniteData F)
    {n : ℕ} (tests : Fin n → (O 2).effects) where
  coordinates : ∀ a, Generated (F a) (O a).states (d.total a)
  present : ∀ a, 1 ≤ a → Nontrivial (F a).Space
  empty : Subsingleton (F 0).Space
  trial : ∀ a b, 1 ≤ a → 1 ≤ b → Trial O d a b
  mix : ∀ a, A1 (O a)
  joint : ∀ a b ha hb, A9 (trial a b ha hb).E
  left : ∀ a b ha hb, accepted (trial a b ha hb).E
  right : ∀ a b ha hb, accepted (WeightedTables.swap (trial a b ha hb).E)
  group : ∀ a, ∀ e ∈ insert (0 : Module.Dual ℝ (F a).Space) (O a).effects,
    A3 (O a) (BinaryRecords.table (d.total a) e)
  bit : BitCoordinates (trial 2 2 (by decide) (by decide)).E tests
  closed : A6 (trial 2 2 (by decide) (by decide)).E tests
  tomography : ∀ a b ha hb, A11 (trial a b ha hb).E

namespace Normalized
variable {n : ℕ} {p : Fin n → (O 2).effects} (D : Normalized O d p)

include D

theorem weighted : WeightedPreparations O d := weightedPreparations_iff.mpr ⟨D.mix,D.coordinates,D.present⟩

/-- This uses the very same grouping rule as the joint readouts. -/
theorem binary (a : ℕ) : BinaryTests (O a) (d.total a) :=
  (BinaryRecords.regroup _ _ _ (D.weighted.spans a)).mp (D.group a)

theorem frequencies : JointFrequencies O d :=
  ⟨D.binary,fun a b ha hb =>
    ⟨(D.trial a b ha hb).total D.weighted D.binary,
      fun _ hz _ he _ hf => (D.trial a b ha hb).positive D.weighted hz he hf⟩⟩

theorem ports : PortConditioning O d := by
  intro a b ha hb z hz
  exact ⟨fun _ he => (D.trial a b ha hb).condition_left D.weighted D.binary
    (D.left a b ha hb) hz he,
    fun _ hf => (D.trial a b ha hb).condition_right D.weighted D.binary
      (D.right a b ha hb) hz hf⟩

theorem separates (a : ℕ) : Separates (A := F a) (O a).effects := by
  by_cases ha : 1 ≤ a
  · let t := D.trial a 2 ha (by decide)
    let r := D.trial 2 2 (by decide) (by decide)
    have eq : StateFromTests.coords t.E p = StateFromTests.coords r.E p := by
      funext x i
      exact (t.second x (p i)).trans (r.second x (p i)).symm
    have h7 : BitCoordinates t.E p := by
      refine ⟨?_,D.bit.2⟩
      unfold A4
      rw [eq]
      exact D.bit.1
    have h8 : A6 t.E p := by unfold A6; rw [eq]; exact D.closed
    exact t.local_separation D.weighted D.binary
      (StateFromTests.separation t.E p (D.joint _ _ _ _)
        (t.both_outcomes D.weighted D.binary (D.left _ _ _ _)) h7 h8
        (D.tomography _ _ _ _))
  · have h : a = 0 := by omega
    subst a
    exact fun _ _ _ _ _ => D.empty.elim _ _

theorem determined : WeightedTomography O d :=
  ⟨D.separates,fun a b ha hb => (D.trial a b ha hb).joint_injective D.weighted
    D.binary (D.tomography a b ha hb)⟩

theorem marginals : JointPreparations O d := by
  intro a b ha hb x hx y hy
  let t := D.trial a b ha hb
  obtain ⟨z,l,r⟩ := D.joint a b ha hb ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨z.val,z.property,fun e he => ?_,?_⟩
  · exact (t.marginal_left (D.binary b).1 (D.weighted.unit b) z ⟨e,he⟩).trans
      (congrArg (fun u : (O a).states => e u.val) l)
  · exact (t.right_vector (D.binary a).1 (D.weighted.unit a) (D.separates b) z).trans
      (congrArg Subtype.val r)

theorem weighted_laws :
    WeightedPreparations O d ∧ JointPreparations O d ∧ PortConditioning O d ∧ JointFrequencies O d ∧ WeightedTomography O d :=
  ⟨D.weighted,D.marginals,D.ports,D.frequencies,D.determined⟩

end Normalized
end
end Theory.FiniteData
