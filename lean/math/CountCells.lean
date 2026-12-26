import Mathlib
import math.Irreducible

/-!
# Finite partitions of an independent sample by the number of hits
-/
namespace Theory.CountCells
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology Classical
noncomputable section

variable {X : Type} {A : Set X}

def hits (n : ℕ) (A : Set X) (x : ℕ → X) : Finset ℕ :=
  (Finset.range n).filter (fun i => x i ∈ A)

def tally (n : ℕ) (A : Set X) (x : ℕ → X) : ℕ := (hits n A x).card

theorem tally_le (n : ℕ) (A : Set X) (x : ℕ → X) : tally n A x ≤ n := by
  simpa [tally, hits] using (Finset.card_filter_le (Finset.range n) (fun i => x i ∈ A))

def cell (n k : ℕ) (A : Set X) := {x | tally n A x = k}

theorem partition (n : ℕ) (A : Set X) (x : ℕ → X) :
    ∃! k : Fin (n+1), x ∈ cell n k A := by
  refine ⟨⟨_, Nat.lt_succ_of_le (tally_le n A x)⟩, rfl, ?_⟩
  exact fun k hk => Fin.ext (Eq.symm hk)

def pattern (n : ℕ) (A : Set X) (s : Finset ℕ) := {x | hits n A x = s}

theorem expand_cell (n k : ℕ) (A : Set X) :
    cell n k A = ⋃ s ∈ (Finset.range n).powersetCard k, pattern n A s := by
  ext x
  simp only [cell, pattern, mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard]
  constructor
  · exact fun h => ⟨hits n A x, ⟨Finset.filter_subset _ _, h⟩, rfl⟩
  · rintro ⟨s,⟨_,h⟩,rfl⟩
    exact h

theorem pattern_cylinder (n : ℕ) (A : Set X) {s : Finset ℕ} (hs : s ⊆ Finset.range n) :
    pattern n A s = (↑(Finset.range n) : Set ℕ).pi (fun i => if i ∈ s then A else Aᶜ) := by
  ext x
  constructor
  · intro h i hi
    have e : hits n A x = s := h
    have h' : i ∈ s ↔ x i ∈ A := by
      rw [← e, hits, Finset.mem_filter]
      exact and_iff_right hi
    dsimp only
    split
    · exact h'.mp ‹_›
    · exact mt h'.mpr ‹_›
  · intro h
    apply Finset.ext
    intro i
    rw [hits, Finset.mem_filter]
    by_cases hi : i ∈ s
    · have hx := h i (hs hi)
      simp only [ite_eq_left hi] at hx
      exact iff_of_true ⟨hs hi,hx⟩ hi
    · refine iff_of_false (fun m => ?_) hi
      have hx := h i m.1
      simp only [ite_eq_right hi, mem_compl_iff] at hx
      exact hx m.2

variable [MeasurableSpace X]

theorem pattern_measurable (n : ℕ) (ha : MeasurableSet A) {s : Finset ℕ}
    (hs : s ⊆ Finset.range n) : MeasurableSet (pattern n A s) := by
  rw [pattern_cylinder n A hs]
  apply MeasurableSet.pi (Finset.countable_toSet _)
  intro i _
  split
  · exact ha
  · exact ha.compl

theorem cell_measurable (n k : ℕ) (ha : MeasurableSet A) : MeasurableSet (cell n k A) := by
  rw [expand_cell]
  exact Finset.measurableSet_biUnion _ fun _ h => pattern_measurable n ha (Finset.mem_powersetCard.mp h).1

theorem tally_measurable (n : ℕ) (ha : MeasurableSet A) : Measurable (tally n A) :=
  measurable_to_countable' fun k => cell_measurable n k ha
abbrev iid (μ : Measure X) [IsProbabilityMeasure μ] := Measure.infinitePi (fun _ : ℕ => μ)

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem pattern_mass (n : ℕ) (ha : MeasurableSet A) (hp : μ A = ENNReal.ofReal (1/2))
    {s : Finset ℕ} (hs : s ⊆ Finset.range n) :
    iid μ (pattern n A s) = ENNReal.ofReal (1/2) ^ n := by
  have hq : μ Aᶜ = ENNReal.ofReal (1/2) := by
    rw [prob_compl_eq_one_sub ha, hp, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [pattern_cylinder n A hs, iid, Measure.infinitePi_pi _ (by
    intro i _
    split
    · exact ha
    · exact ha.compl)]
  have h (i : ℕ) : μ (if i ∈ s then A else Aᶜ) = ENNReal.ofReal (1/2) := by
    split
    · exact hp
    · exact hq
  simp [h]

def mass (n k : ℕ) := (n.choose k : ℝ) * (1/2)^n

theorem cell_mass (n k : ℕ) (ha : MeasurableSet A) (hp : μ A = ENNReal.ofReal (1/2)) :
    (iid μ).real (cell n k A) = mass n k := by
  let L := (Finset.range n).powersetCard k
  have hd : (L : Set (Finset ℕ)).PairwiseDisjoint (pattern n A) := by
    rw [pairwiseDisjoint_iff]
    rintro s _ t _ ⟨x,hx,hx'⟩
    exact Eq.trans (Eq.symm hx) hx'
  have hm : ∀ s ∈ L, MeasurableSet (pattern n A s) :=
    fun _ h => pattern_measurable n ha (Finset.mem_powersetCard.mp h).1
  rw [Measure.real_def, expand_cell, measure_biUnion_finset hd hm,
    Finset.sum_congr (s₂ := L) rfl (fun _ h => pattern_mass n ha hp
      (Finset.mem_powersetCard.mp h).1), Finset.sum_const, nsmul_eq_mul]
  simp [mass, L, Finset.card_powersetCard]

omit [MeasurableSpace X] in
theorem tally_eq_sum (n : ℕ) (A : Set X) (x : ℕ → X) :
    (tally n A x : ℝ) = ∑ i ∈ Finset.range n, A.indicator (fun _ => (1:ℝ)) (x i) := by
  simp only [tally, hits, indicator, Finset.sum_boole]

theorem frequency (μ : Measure X) [IsProbabilityMeasure μ] (ha : MeasurableSet A) :
    ∀ᵐ x ∂iid μ, Tendsto (fun n : ℕ => (tally n A x : ℝ) / n) atTop (𝓝 (μ.real A)) := by
  let f := A.indicator (fun _ => (1:ℝ))
  let Z (i : ℕ) (x : ℕ → X) := f (x i)
  have mf : Measurable f := measurable_const.indicator ha
  have ev (i : ℕ) : MeasurePreserving (Function.eval i) (iid μ) μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have ms (i : ℕ) : Measurable (Z i) := mf.comp (ev i).measurable
  have laws (i : ℕ) : Measure.map (Z i) (iid μ) = Measure.map f μ := by
    change Measure.map (f ∘ Function.eval i) (iid μ) = _
    rw [← Measure.map_map mf (ev i).measurable, (ev i).map_eq]
  have hi : Integrable (Z 0) (iid μ) :=
    (integrable_const (1:ℝ)).indicator (ha.preimage (ev 0).measurable)
  have ind : iIndepFun Z (iid μ) :=
    iIndepFun_infinitePi (X := fun _ : ℕ => f) (fun _ => mf)
  have idt (i : ℕ) : IdentDistrib (Z i) (Z 0) (iid μ) (iid μ) :=
    ⟨(ms i).aemeasurable,(ms 0).aemeasurable,(laws i).trans (laws 0).symm⟩
  have mean : (∫ x, Z 0 x ∂iid μ) = μ.real A := by
    change (∫ x, f (Function.eval 0 x) ∂iid μ) = _
    rw [← integral_map (ev 0).measurable.aemeasurable mf.aestronglyMeasurable, (ev 0).map_eq]
    simp [f, integral_indicator ha]
  have strong := strong_law_ae_real Z hi (fun _ _ h => ind.indepFun h) idt
  rw [mean] at strong
  simp_rw [tally_eq_sum]
  exact strong


end
end Theory.CountCells
