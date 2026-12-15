import FromAxioms.QuantumFaces
import FromAxioms.QuantumPairExample

/-!
# The reconstruction inputs can hold together

On the complex cone family the iterated table chart simply numbers the
binary words. This lets us check locality, processing and the face
conditions on the same operations at all capacities.
-/
namespace FromAxioms.QuantumExample
open Matrix QuantumReadings QuantumSystems QuantumCone BitCoords QubitFromModel
open ThreeDimensions TwoBits PairTables PairWigner PairGroup PairGates
open StateAutomorphisms KadisonWigner UnitaryActions LevelFace AnyLevels
open QuantumOperations QuantumPairExample ManyBitPauli ManyTables TableLocality
open RegisterModel RegisterPair QuantumTheory
open scoped ComplexOrder
noncomputable section

def sites : Sites quantumSystem := fun _ => LinearEquiv.refl ℝ _

theorem aligned : Aligned model.chart axesChart sites := by
  intro i
  refine ⟨AffineEquiv.refl ℝ _,by change id '' _ = _; rw [Set.image_id],rfl,?_⟩
  intro x a hx
  change blochChart.coords x = (1,labels.symm (labels a))
  rw [labels.symm_apply_apply]
  exact hx

theorem assembly (n : ℕ) : assemble model.tables sites n = LinearEquiv.refl ℝ _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply LinearEquiv.ext
    intro x
    change kronEquiv (size n) 2 (TensorProduct.congr (assemble model.tables sites n)
      (LinearEquiv.refl ℝ _) ((kronEquiv (size n) 2).symm x)) = x
    rw [ih,TensorProduct.congr_refl_refl,LinearEquiv.refl_apply]
    exact (kronEquiv (size n) 2).apply_symm_apply x

theorem numbered (n : ℕ) : matrix model.tables sites n = chart (number n) := by
  apply LinearMap.ext
  intro x
  change (assemble model.tables sites n x).val.submatrix (number n) (number n) = _
  rw [assembly]
  rfl

theorem normalized (n : ℕ) :
    (family (size n)).states = preparations model.tables sites n := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    change (matrix model.tables sites n x).trace.re = _
    rw [numbered,chart_trace,hx.2,Complex.one_re]
  · intro hx
    have ht := trace_one _ _ hx
    rw [numbered,chart_trace] at ht
    exact ⟨hx.1,ht⟩

theorem compatible (n : ℕ) :
    CompatibleCharts model.tables sites n pairChanges standard (family (size n)).changes := by
  intro i j h R hr
  obtain ⟨U,hu,he⟩ := exact_pair.2 R hr
  obtain ⟨g,hg,hg'⟩ := gate (number n) (onPair_unitary h hu)
  refine ⟨g,hg,fun A ha B hb hB Y _ x hx => ?_⟩
  have hb' : conjN U A = B := point_inj (conj_mem hu ha) hb ((he A ha).symm.trans hB)
  rw [numbered] at hx ⊢
  rw [hg',hx,place_conj,hb']

theorem pair_restriction (n : ℕ) (e : Index ↪ Bits (n+1)) :
    Restriction (family (size n)) (chart (number n)) e pairChanges standard := by
  intro f hf g hg h
  obtain ⟨U,_,he⟩ := change (number n) hf
  have hm : Set.MapsTo g (densities Index) (densities Index) :=
    fun x hx => hg.subset ⟨x,hx,rfl⟩
  have he' (X) (hx : X ∈ densities Index) : conjN U (padN e X) = padN e (g X) := by
    obtain ⟨x,ha,ha'⟩ := (chart_states (number n)).symm.subset (pad_mem e hx)
    exact (congrArg (conjN U) ha').symm.trans ((he x).symm.trans (h X hx x ha ha'))
  obtain ⟨hu,hU⟩ := restrict_unitary e hm he'
  obtain ⟨_,R,hr,hR⟩ := exact_pair.1 _ hu
  exact ⟨R,hr,fun X hx => by rw [hR X hx,hU hx]⟩

def select (n k : ℕ) (h : k ≤ size n) : Fin k ↪ Bits (n+1) :=
  (Fin.castLEEmb h).trans (number n).symm.toEmbedding

theorem consistent (n : ℕ) (hn : 1 ≤ n) :
    ConsistentTables model.tables sites n pairChanges standard (family (size n)) := by
  refine ⟨normalized n,?_,compatible n,?_,?_⟩
  · intro x hx
    rw [numbered]
    exact (Complex.nonneg_iff.mp (((chart_mem (number n) x).mpr hx).1.diag_nonneg)).1
  · rw [numbered]
    have h4 : 4 ≤ size n := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n+1 by omega)
    exact ⟨(finProdFinEquiv.toEmbedding.trans (select n 4 h4)),pair_restriction n _⟩
  · rw [numbered]
    exact processing _

theorem registers : RegisterInputs model family axesChart standard := by
  intro n hn
  refine ⟨sites,aligned,consistent n hn,fun k _ hk => ?_⟩
  rw [numbered]
  exact ⟨select n k hk,QuantumFaces.face _ _⟩

end
end FromAxioms.QuantumExample

namespace FromAxioms.QuantumTheory
open QuantumExample QuantumOperations QuantumPairExample QuantumChanges
open QuantumSystems PairWigner PairGates ThreeDimensions TwoBits

/-- The actual model of weighted complex matrices with all unitary changes
and bounded readings satisfies the operational inputs at every level. -/
theorem quantum_theory_meets_axioms : Inputs model family := by
  intro _ _
  refine ⟨axesChart,coordinates,quantum_pair_inputs.1,quantum_pair_inputs.2,?_⟩
  intro _ _ _
  exact ⟨standard,Or.inl rfl,by change id '' _ = _; rw [Set.image_id]; exact pairStates_eq,
    restriction,registers⟩

theorem reconstructed_example (N : ℕ) (hN : 1 ≤ N) : Reconstructed family N := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := quantum_theory_from_axioms model family quantum_theory_meets_axioms
  exact h N hN

end FromAxioms.QuantumTheory
