import FromAxioms.SheetCalibration
import FromAxioms.PhysicalSources

/-!
# Finite cells storing a uniform message

The joint outcomes include the message and the internal state of the
memory. A label can occur in several outcomes. Each individual outcome
therefore has probability at most the reciprocal of the message count.
-/
namespace FromAxioms
noncomputable section
open Set Real Spacelike MeasureTheory SourceNode

namespace StorageReadings

structure Register (W : ℕ) where
  size : ℕ
  tag : Fin size → Fin W
  p : Fin size → ℝ
  possible : ∀ i, p i ∈ Ioo (0:ℝ) 1
  total : ∑ i, p i = 1
  uniform : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => tag i = j), p i = 1 / (W : ℝ)

variable {W : ℕ}

def entropy (R : Register W) := ∑ i, R.p i * (-log (R.p i))

theorem bound (R : Register W) (hw : 0 < W) : log W ≤ entropy R := by
  have hw' : (0:ℝ) < W := by exact_mod_cast hw
  calc
    _ = ∑ i, R.p i * log W := by rw [← Finset.sum_mul,R.total,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (R.possible i).1.le
      have p : R.p i ≤ 1 / (W:ℝ) := by
        rw [← R.uniform (R.tag i)]
        exact Finset.single_le_sum (f := R.p) (fun j _ => (R.possible j).1.le)
          (by simp)
      have h := Real.log_le_log (R.possible i).1 p
      rw [Real.log_div one_ne_zero hw'.ne',Real.log_one,zero_sub] at h
      exact le_neg.mpr h

theorem positive (R : Register W) : 0 < entropy R := by
  have hn : 0 < R.size := by
    by_contra! h
    have ht := R.total
    have he : Finset.univ = (∅ : Finset (Fin R.size)) := by
      ext i
      exact (not_lt_of_ge (Nat.zero_le i.val) (i.isLt.trans_le h)).elim
    rw [he,Finset.sum_empty] at ht
    exact zero_ne_one ht
  exact Finset.sum_pos (fun i _ =>
    mul_pos (R.possible i).1 (neg_pos.mpr (Real.log_neg (R.possible i).1 (R.possible i).2)))
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩

end StorageReadings
open StorageReadings

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {D : Sweep (Measure.count (α := X))} {r : X → Set ℝ} {W : ℕ}

/-- The region is a finite union of closed cells on each ray.
The density integrated there reads the joint entropy, before
discarding any internal memory label. -/
structure SourceNode.A19.storage (D : Sweep (Measure.count (α := X)))
    (r : X → Set ℝ) (W : ℕ) : Prop where
  messages : 0 < W
  cells : ∀ y, ∃ n : ℕ, ∃ a b : Fin n → ℝ, r y = (⋃ i, Icc (a i) (b i)) ∧
    ∀ i, 0 ≤ a i ∧ b i ≤ D.L y
  read : ∃ R : Register W, D.regionEntropy r = entropy R

namespace StorageReadings

omit [Fintype X] [MeasurableSingletonClass X] in
theorem cover (C : Cones X) (lab : A19.storage D r W) :
    C.Covers D.L r ∧ ∀ y, MeasurableSet (r y) := by
  constructor
  · intro y x hx
    apply (C.past_iff D.length).mpr
    obtain ⟨n,a,b,e,ends⟩ := lab.cells y
    rw [e] at hx
    obtain ⟨i,lo,hi⟩ := mem_iUnion.mp hx
    exact ⟨(ends i).1.trans lo,hi.trans (ends i).2⟩
  · intro y
    obtain ⟨n,a,b,e,_⟩ := lab.cells y
    rw [e]
    exact MeasurableSet.iUnion fun _ => measurableSet_Icc

theorem localized_record (C : Cones X) (lab : A19.storage D r W) :
    C.Covers D.L r ∧ 0 < D.regionEntropy r ∧ log W ≤ D.regionEntropy r ∧
    (∀ y, MeasurableSet (r y)) ∧
    (∀ y x, x ∈ r y → 0 ≤ (D.j y).u (0,x)) ∧
    (∀ y, IntegrableOn (fun x => (D.j y).u (0,x)) (r y)) ∧
    Integrable (fun y => (D.j y).onSlice (r y)) Measure.count ∧
    Nonempty (D.Record r W) := by
  obtain ⟨past,meas⟩ := cover C lab
  obtain ⟨R,read⟩ := lab.read
  have pos : 0 < D.regionEntropy r := (positive R).trans_eq read.symm
  have fit : log W ≤ D.regionEntropy r := (bound R lab.messages).trans_eq read.symm
  have law := Measure.ae_count_iff.mp D.localLaw
  have sub (y : X) : r y ⊆ Icc 0 (D.L y) := fun x hx =>
    (C.past_iff D.length).mp (past y x hx)
  have nn (y : X) (x : ℝ) (hx : x ∈ r y) : 0 ≤ (D.j y).u (0,x) := by
    have h := (law y).future x (sub y hx) 0 (left_mem_Icc.mpr (sub y hx).1)
    exact h.1.trans h.2
  have loc (y : X) : IntegrableOn (fun x => (D.j y).u (0,x)) (r y) := by
    have cont : Continuous (fun x => (D.j y).u (0,x)) :=
      (law y).time_cont.comp (continuous_const.prodMk continuous_id)
    exact (cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set (sub y)
  exact ⟨past,pos,fit,meas,nn,loc,Integrable.of_finite,
    ⟨SheetCalibration.localized D r pos meas nn loc Integrable.of_finite lab.messages fit⟩⟩

theorem crosses (C : Cones X) (lab : A19.storage D r W) (closed : D.NoLeakage) :
    log W ≤ D.sheetEntropy := by
  obtain ⟨past,_,_,_,_,_,_,⟨record⟩⟩ := localized_record C lab
  rw [← AreaCapacity.record_entropy lab.messages]
  exact record.crosses past closed

end StorageReadings
end
end FromAxioms
