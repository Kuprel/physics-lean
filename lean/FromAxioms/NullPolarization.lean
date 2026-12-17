import FromAxioms.NullStressProfile

/-!
# Polarization of the field and the boost

For a pair of coherent vectors there are three diagonal evaluations
that recover both the mixed normal product and the mixed generator.
This uses polarization of the labels in the one-particle space.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

open FromAxioms.NullStress.Core
variable (v w : Core) (C D : Cut)

def sumLabel := v.plus w
def diffLabel := (scale I v).plus (scale (-I) w)
def both := (sumLabel v w).plus (diffLabel v w)

def combine (a b d : ℂ) := (a-b + I*(d-a-b))/4

theorem label_left :
    label C (sumLabel v w) - I • label C (diffLabel v w) = (2:ℂ) • label C v := by
  simp only [sumLabel,diffLabel,label,plus,scale,map_add,map_smul,smul_add,smul_smul,
    map_neg,smul_neg,I_mul_I,neg_neg,neg_smul,one_smul,two_smul]
  abel

theorem label_right :
    label C (sumLabel v w) + I • label C (diffLabel v w) = (2:ℂ) • label C w := by
  simp only [sumLabel,diffLabel,label,plus,scale,map_add,map_smul,smul_add,smul_smul,
    map_neg,smul_neg,I_mul_I,neg_neg,neg_smul,one_smul,two_smul]
  abel

theorem label_both :
    label C (both v w) = label C (sumLabel v w) + label C (diffLabel v w) :=
  map_add C.T _ _

theorem coefficient_mix (s : ℝ) :
    v.coefficient w C D s =
      combine ((sumLabel v w).coefficient (sumLabel v w) C D s)
        ((diffLabel v w).coefficient (diffLabel v w) C D s)
        ((both v w).coefficient (both v w) C D s) := by
  have h := congrArg₂ (fun x y : One => ⟪x,D.boostAt s y⟫_ℂ)
    (label_left v w C) (label_right v w C)
  simp only [map_add,map_smul,inner_sub_left,inner_add_right,inner_smul_left,inner_smul_right,
    conj_I,map_ofNat] at h
  simp only [coefficient,combine,label_both,map_add,inner_add_left,inner_add_right]
  linear_combination -h / 4 + ⟪label C (diffLabel v w),D.boostAt s
    (label C (diffLabel v w))⟫_ℂ / 4 * I_sq

def realField (x : Core) (C : Cut) (a : One) :=
  linearSymbol a (label C x) (label C x)

theorem field_mix (a : One) :
    realField (sumLabel v w) C a + I * realField (diffLabel v w) C a =
      2 * linearSymbol a (label C v) (label C w) := by
  have h := congrArg₂ (linearSymbol a) (label_left v w C) (label_right v w C)
  simp only [linearSymbol,inner_sub_left,inner_add_right,inner_smul_left,inner_smul_right,
    conj_I,map_ofNat] at h
  unfold realField linearSymbol
  linear_combination h

theorem kernel_complex (a b : One) :
    (kernel (state C v) a b : ℂ) = realField v C a * realField v C b := by
  have e (y : One) : realField v C y = ↑(2 * (⟪y,label C v⟫_ℂ).re) := by
    rw [realField,linearSymbol,← inner_conj_symm (label C v) y,add_comm,add_conj]
  rw [e,e,kernel,state,normal_coherent,ofReal_mul]

theorem kernel_mix (a b : One) :
    linearSymbol a (label C v) (label C w) * linearSymbol b (label C v) (label C w) =
      combine (kernel (state C (sumLabel v w)) a b)
        (kernel (state C (diffLabel v w)) a b) (kernel (state C (both v w)) a b) := by
  have e (x : One) : realField (both v w) C x =
      realField (sumLabel v w) C x + realField (diffLabel v w) C x := by
    simp only [realField,linearSymbol,label_both,inner_add_right,inner_add_left]
    ring
  have f (x : One) : linearSymbol x (label C v) (label C w) =
      (realField (sumLabel v w) C x + I * realField (diffLabel v w) C x)/2 := by
    rw [field_mix]
    ring
  simp only [kernel_complex,e,f,combine]
  linear_combination realField (diffLabel v w) C a * realField (diffLabel v w) C b / 4 * I_sq

variable {C : Cut} {ℏ : ℝ} {z : ℂ} {A t : ℝ} {K L M : One → One → ℝ} {e f g : ℝ}

theorem Profile.combine_real (h : Profile C ℏ z A t K e) (k : Profile C ℏ z A t L f)
    (j : Profile C ℏ z A t M g) (c : ℂ) :
    Profile C ℏ z A t (fun x y => (c * combine (K x y) (L x y) (M x y)).re)
      (c * combine e f g).re := by
  have eq (a b d : ℝ) : (c * combine a b d).re =
      (c.re+c.im)/4 * a + (c.im-c.re)/4 * b + (-c.im/4) * d := by
    simp [combine,div_eq_mul_inv]
    ring
  simp only [eq]
  exact ((h.mul _).add (k.mul _)).add (j.mul _)

end LinearDomain

end
end FromAxioms.NullStress
