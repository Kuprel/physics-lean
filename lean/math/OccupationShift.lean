import math.BosonLevels

/-!
# A weighted shift on a countable occupation basis

An injective change of label and a real rate determine raising and
lowering. The coordinate tests below make sense even for unbounded
rates. A proposed output must itself be square summable.
-/
namespace Theory.OccupationShift
noncomputable section
set_option autoImplicit false
open DiagonalEnergy BosonLevels
open scoped InnerProductSpace
variable {ι : Type*} [DecidableEq ι]

structure Shift (ι : Type*) where
  push : ι → ι
  inj : Function.Injective push
  rate : ι → ℝ

namespace Shift
variable (S : Shift ι)

open scoped Classical in
def out (up : Bool) (i : ι) : Space ι :=
  if up then (S.rate i : ℂ) • basis (S.push i)
  else if h : i ∈ Set.range S.push then (S.rate h.choose : ℂ) • basis h.choose else 0

theorem raise (i : ι) : S.out true i = (S.rate i : ℂ) • basis (S.push i) := by
  simp [out]

theorem lower (i : ι) : S.out false (S.push i) = (S.rate i : ℂ) • basis i := by
  have h : S.push i ∈ Set.range S.push := ⟨i,rfl⟩
  simp [out,h,S.inj h.choose_spec]

theorem ground {i : ι} (h : i ∉ Set.range S.push) : S.out false i = 0 := by
  simp [out,h]

def Acts (up : Bool) (x y : Space ι) : Prop := ∀ i, y i = ⟪S.out (!up) i,x⟫_ℂ

variable {S} {x y : Space ι}

theorem Acts.up (h : S.Acts true x y) (i : ι) : y (S.push i) = S.rate i * x i := by
  rw [h,Bool.not_true,S.lower,inner_smul_left,Complex.conj_ofReal,read_basis]

theorem Acts.missing (h : S.Acts true x y) (i : ι) (hi : i ∉ Set.range S.push) : y i = 0 := by
  rw [h,Bool.not_true,S.ground hi,inner_zero_left]

theorem Acts.down (h : S.Acts false x y) (i : ι) : y i = S.rate i * x (S.push i) := by
  rw [h,Bool.not_false,S.raise,inner_smul_left,Complex.conj_ofReal,read_basis]

theorem raises :
    S.Acts true x y ↔ (∀ i, y (S.push i) = S.rate i * x i) ∧
      (∀ i ∉ Set.range S.push, y i = 0) := by
  refine ⟨fun h => ⟨h.up,h.missing⟩,?_⟩
  rintro ⟨h,k⟩ i
  by_cases hi : i ∈ Set.range S.push
  · obtain ⟨i,rfl⟩ := hi
    rw [h,Bool.not_true,S.lower,inner_smul_left,Complex.conj_ofReal,read_basis]
  rw [k i hi,Bool.not_true,S.ground hi,inner_zero_left]

theorem lowers : S.Acts false x y ↔ ∀ i, y i = S.rate i * x (S.push i) := by
  refine ⟨fun h => h.down,fun h i => ?_⟩
  rw [h,Bool.not_false,S.raise,inner_smul_left,Complex.conj_ofReal,read_basis]

theorem expansion (x : Space ι) : HasSum (fun i => x i • basis i) x := by
  have e (i : ι) : x i • basis i = ket i (x i) := by
    rw [basis,← FockMotion.ket_mul,mul_one]
  simp_rw [e]
  exact lp.hasSum_single (by simp) x

theorem Acts.sum {up : Bool} (h : S.Acts up x y) :
    HasSum (fun i => x i • S.out up i) y := by
  cases up with
  | false =>
    rw [← S.inj.hasSum_iff (fun i hi => by rw [S.ground hi,smul_zero])]
    simpa only [Function.comp_def,S.lower,h.down,smul_smul,mul_comm] using expansion y
  | true =>
    have e := (S.inj.hasSum_iff (fun i hi => by
      change y i • basis i = 0
      rw [h.missing i hi,zero_smul])).mpr (expansion y)
    simpa only [Function.comp_def,S.raise,h.up,smul_smul,mul_comm] using e

end Shift
end
end Theory.OccupationShift
