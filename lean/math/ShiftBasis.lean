import math.ShiftOperators

/-!
# Matrix elements on the occupation basis
-/
namespace Theory.OccupationShift.Shift
noncomputable section
set_option autoImplicit false
open DiagonalEnergy BosonLevels
variable {ι : Type*} [DecidableEq ι] (S : Shift ι)

theorem created (i : ι) :
    (basis i,(S.rate i:ℂ) • basis (S.push i)) ∈ (S.operator true).graph := by
  rw [graph_pair,raises]
  constructor
  · intro j
    simp only [basis,ket,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,lp.single_apply,Pi.single_apply,
      S.inj.eq_iff]
    split <;> simp_all
  · intro j h
    have ne : j ≠ S.push i := fun e => h ⟨i,e.symm⟩
    simp only [basis,ket,FunLike.coe_smul,Pi.smul_apply,lp.single_apply,Pi.single_eq_of_ne ne,smul_zero]

theorem destroyed (i : ι) :
    (basis (S.push i),(S.rate i:ℂ) • basis i) ∈ (S.operator false).graph := by
  rw [graph_pair,lowers]
  intro j
  simp only [basis,ket,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,lp.single_apply,Pi.single_apply,
    S.inj.eq_iff]
  split <;> simp_all

theorem kills {i : ι} (hi : i ∉ Set.range S.push) :
    (basis i,0) ∈ (S.operator false).graph := by
  rw [graph_pair,lowers]
  intro j
  have ne : S.push j ≠ i := fun e => hi ⟨j,e⟩
  simp [basis,ket,lp.single_apply,ne]

end
end Theory.OccupationShift.Shift
