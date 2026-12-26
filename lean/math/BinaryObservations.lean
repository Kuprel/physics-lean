import math.ObservedTests
import math.OrderedLaboratories

namespace Theory.BinarySubspaces
noncomputable section
open Set StateCount Laboratory Reconstruction PairTables

variable {F : ℕ → StateCount.System} {T : Tomography F}
    {L : Labs T} (D : Dynamics L)

/-- At one level the count satisfies d = d². A normalized point, if
present, is nonzero, so it spans the space. -/
theorem one_state : (observed D 1).states.Subsingleton := by
  intro x hx y hy
  let w := (L.tests 1).total
  have ex : w x = 1 := hx.2
  have ey : w y = 1 := hy.2
  have ne : x ≠ 0 := by
    intro h
    rw [h,map_zero] at ex
    exact zero_ne_one ex
  let _ : Nontrivial (F 1).Space := ⟨x,0,ne⟩
  have hp : 0 < K F 1 := Module.finrank_pos
  have prod : K F 1 = K F 1 * K F 1 :=
    count_multiplies F (tables L) 1 1 le_rfl le_rfl
  have dim : Module.finrank ℝ (F 1).Space = 1 :=
    Nat.eq_of_mul_eq_mul_left hp (prod.symm.trans (mul_one _).symm)
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_ne_zero' x ne).mp dim y
  have h : r = 1 := by
    have eq := congrArg w hr
    rwa [map_smul,smul_eq_mul,ex,ey,mul_one] at eq
  rwa [h,one_smul] at hr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S)

/-- Calibration in the forward direction already identifies every
weight-one point of the chart with a normalized preparation. -/
theorem preparation (cal : UnitOnBase (L.tests 2).weight C) {a : V} (ha : a ∈ S) :
    ∃ x ∈ (observed D 2).states, C.coords x = (1,a) := by
  obtain ⟨x,hx,h⟩ := C.image.symm.subset
    (show ((1:ℝ),a) ∈ _ from ⟨1,zero_le_one,a,ha,(one_smul ℝ _).symm⟩)
  have ne : x ≠ 0 := by
    intro hz
    have : (C.coords x).1 = 1 := congrArg Prod.fst h
    rw [hz,map_zero] at this
    exact zero_ne_one this
  obtain ⟨y,hy,eq⟩ := Apart.normalize (L.tests 2).weight hx ne
  refine ⟨x,⟨hx,?_⟩,h⟩
  have h1 : (C.coords x).1 = 1 := congrArg Prod.fst h
  conv_lhs at h1 => rw [eq,map_smul]
  simpa only [Prod.smul_fst,smul_eq_mul,cal y hy,mul_one] using h1

end
end Theory.BinarySubspaces
