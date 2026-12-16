import FromAxioms.CompleteReadouts
import FromAxioms.BinaryDiscrimination
import FromAxioms.BitGeometry

/-!
# Starting the register readout with two distinguishable preparations

A7 gives a nonconstant coordinate and A8 supplies its extreme values.
Rescale the coordinate. A12 gives one available test that distinguishes
the preparations giving the two extreme values.
-/
namespace FromAxioms.SharpReadout
noncomputable section
open Set Laboratory StateCount Reconstruction CompleteReadouts StateFromTests

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T} (D : Dynamics L)

theorem measured {S J P U : Type*} (E : Experiment S (observed D 2).states J P U)
    {n : ℕ} (tests : Fin n → U) (p : Fin n → Module.Dual ℝ (F 2).Space)
    (reads : ∀ x : (observed D 2).states, ∀ i, p i x.val = E.bit x (tests i))
    (a7 : SourceNode.A7 E tests) (a8 : SourceNode.A8 E tests)
    (a12 : SourceNode.A12 (observed D 2))
    [Nontrivial (observed D 2).states] :
    Nonempty (Complete (observed D 2) 2) := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne (↥(observed D 2).states)
  obtain ⟨i,diff⟩ := Function.ne_iff.mp (a7.ne ne)
  have read (x : (observed D 2).states) : p i x.val = coords E tests x i := reads x i
  have compact := BitGeometry.compact E tests a8
  obtain ⟨_,⟨x,rfl⟩,low⟩ := compact.exists_isMinOn (range_nonempty _) (continuous_apply i).continuousOn
  obtain ⟨_,⟨y,rfl⟩,high⟩ := compact.exists_isMaxOn (range_nonempty _) (continuous_apply i).continuousOn
  have bounds (z : (observed D 2).states) : p i x.val ≤ p i z.val ∧ p i z.val ≤ p i y.val := by
    rw [read,read,read]
    exact ⟨low (mem_range_self z),high (mem_range_self z)⟩
  have pos : 0 < p i y.val - p i x.val := by
    by_contra! le
    apply diff
    rw [← read,← read]
    linarith [(bounds a).1,(bounds b).1,(bounds a).2,(bounds b).2]
  let w := (L.tests 2).total
  let e := (p i y.val - p i x.val)⁻¹ • (p i - p i x.val • w)
  have score (z : (observed D 2).states) :
      e z.val = (p i z.val - p i x.val) / (p i y.val - p i x.val) := by
    simp [e,show w z.val = 1 from z.property.2,div_eq_inv_mul]
  have valid : MapsTo e (observed D 2).states (Icc 0 1) := by
    intro z hz
    let u : (observed D 2).states := ⟨z,hz⟩
    rw [score u]
    exact ⟨div_nonneg (sub_nonneg.mpr (bounds u).1) pos.le,
      (div_le_one pos).mpr (sub_le_sub (bounds u).2 le_rfl)⟩
  have ex : e x.val = 0 := by simp [score]
  have ey : e y.val = 1 := by rw [score,div_self pos.ne']
  obtain ⟨g,hg,gx,gy⟩ := a12.distinguish valid x.property y.property ex ey
  refine ⟨⟨![y.val,x.val],![g,w - g],?_,?_,?_,?_⟩⟩
  · intro j
    fin_cases j
    · exact y.property
    · exact x.property
  · intro j
    fin_cases j
    · exact hg
    · exact (L.tests 2).complement _ hg
  · intro j k
    fin_cases j <;> fin_cases k <;>
      simp [gx,gy,show w x.val = 1 from x.property.2,show w y.val = 1 from y.property.2]
  · intro z hz
    simp [Fin.sum_univ_two,show w z = 1 from hz.2]

end
end FromAxioms.SharpReadout
