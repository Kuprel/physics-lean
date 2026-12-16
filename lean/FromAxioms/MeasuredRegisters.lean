import FromAxioms.ReadoutReconstruction
import FromAxioms.PairRecords

/-!
# Calibrating registers with physical inputs

Choose a basis from the actual laboratory states. Compare only real
outcome probabilities on this finite list, with no input about which
products exist or how much they weigh. The tensor construction and the
normalization of a complete measurement then prepare every product
probe at unit weight in the reconstructed port convention.
-/
namespace FromAxioms.MeasuredRegisters
noncomputable section
open scoped ComplexOrder
open Set StateCount ManyTables ManyBitPauli Laboratory Reconstruction CompleteReadouts
open ThreeDimensions TwoBits BitCoords QuantumReadings QuantumCone StateAutomorphisms

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (D : Dynamics L) (b : Sites F) (n : ℕ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} {C : WeightedChart (F 2) S} {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)}

/-- Every one-site density is a physical preparation in the aligned chart. -/
theorem physical_site (ball : ⇑K '' S = unitBall 2) (aligned : RegisterModel.Aligned C K b)
    (k : ℕ) (a : BitMat) (ha : a ∈ densities (Fin 2)) :
    ∃ x ∈ (F 2).cone, (b k x).val = a := by
  let z : (quantumSystem 2).Space := ⟨a,(mem_span_iff _).mpr ha.1.isHermitian⟩
  have first : (blochChart.coords z).1 = 1 := by
    change (a 0 0 + a 1 1).re = 1
    have tr := ha.2
    rw [Matrix.trace,Fin.sum_univ_two] at tr
    exact (congrArg Complex.re tr).trans Complex.one_re
  obtain ⟨t,_,v,hv,eq⟩ := blochChart.image.subset ⟨z,ha.1,rfl⟩
  rw [eq] at first
  change t * 1 = 1 at first
  rw [mul_one] at first
  rw [first,one_smul] at eq
  obtain ⟨A,axis,_,read⟩ := aligned k
  obtain ⟨w,hw,hw'⟩ := axis.symm.subset (labels_ball.subset (mem_image_of_mem _ hv))
  obtain ⟨u,hu,hu'⟩ := ball.symm.subset hw
  obtain ⟨x,hx,hx'⟩ := C.image.symm.subset (show ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ S,
    ((1 : ℝ),u) = r • ((1 : ℝ),y) from ⟨1,zero_le_one,u,hu,(one_smul _ _).symm⟩)
  have same := read x u hx'
  rw [hu',hw',labels.symm_apply_apply,← eq] at same
  exact ⟨x,hx,congrArg Subtype.val (System.injective _ blochChart.faithful same)⟩

local notation "E" => StateCount.System.Space (F (size n))
local notation "O" => observed D (size n)

abbrev inputs (L : Labs T) (n : ℕ) := preparationBasis (L.tests (size n)).weight

/-- A6 uses just the recorded probabilities. -/
def recording (Q : Complete O (size n)) : E →ₗ[ℝ] Register (n+1) :=
  (Matrix.diagonalLinearMap _ ℝ ℂ).comp
    (LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap.comp (Q.p (number n i)))

theorem outcome (Q : Complete O (size n)) (x) (i) :
    (recording D n Q x i i).re = Q.p (number n i) x := by
  change (Matrix.diagonal (fun j => (Q.p (number n j) x : ℂ)) i i).re = _
  rw [Matrix.diagonal_apply_eq,Complex.ofReal_re]

def Matches (Q : Complete O (size n)) : Prop :=
  ∀ i j, Q.p (number n j) (inputs L n i) = (matrix (Laboratory.tables L) b n (inputs L n i) j j).re

theorem everywhere (Q : Complete O (size n)) (agree : Matches D b n Q) (x) (j) :
    (recording D n Q x j j).re = (matrix (Laboratory.tables L) b n x j j).re := by
  rw [outcome]
  exact LinearMap.congr_fun (show Q.p (number n j) =
    RegisterReadout.output (matrix (Laboratory.tables L) b n) j from (inputs L n).ext (fun i => agree i j)) x

theorem prepared (ball : ⇑K '' S = unitBall 2) (aligned : RegisterModel.Aligned C K b)
    (Q : Complete O (size n)) (agree : Matches D b n Q) (i) :
    RegisterProbes.basis (Laboratory.tables L) b n i ∈ (O).states := by
  have eq := RegisterReadout.total (Laboratory.tables L) b (L.tests (size n)).weight
    (recording D n Q) (by
      intro x hx
      simp only [outcome]
      exact ((number n).sum_comp (fun k => Q.p k x)).trans (Q.total x hx))
    (fun _ _ x _ j => everywhere D b n Q agree x j)
  refine ⟨RegisterProbes.physical (Laboratory.tables L) b n (physical_site b ball aligned) i,?_⟩
  rw [eq]
  change (matrix (Laboratory.tables L) b n _).trace.re = 1
  rw [RegisterProbes.trace_one,Complex.one_re]

/-- The remaining comparison is made on the measured state basis.
The readout must use the same choice of ports as A14. -/
def Ports (G : PairFromModel.Changes) (J : PairWigner.Chart) : Prop :=
  SourceNode.A14 (Laboratory.tables L) (observed D) b G J ∧
    ∃ Q : ∀ n, Complete (observed D (size n)) (size n),
      ∀ n, 1 ≤ n → SourceNode.A6 (observed D (size n)) (recording D n (Q n)) ∧
        Matches D b n (Q n)

theorem records (ball : ⇑K '' S = unitBall 2) (aligned : RegisterModel.Aligned C K b)
    {G : PairFromModel.Changes} {J : PairWigner.Chart} (ports : Ports D b G J) :
    ReadoutReconstruction.Records D b G J := by
  obtain ⟨access,Q,h⟩ := ports
  exact ⟨access,fun n => recording D n (Q n),fun n hn => (h n hn).1,
    fun n hn => prepared D b n ball aligned (Q n) (h n hn).2,
    fun n hn i j => everywhere D b n (Q n) (h n hn).2 _ j⟩

end
end FromAxioms.MeasuredRegisters
