import math.MaxwellFourTensor
import math.CurvedGauss

/-!
# The four divergence equations in a general optical metric
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

def basis4 : Four → Event
  | inl _ => T
  | inr i => axis i

abbrev TensorField := Event → Tensor

def coeff (U : TensorField) (a b : Four) : Scalar := fun p => U p a b
def der4 (a : Four) := dir (basis4 a)

def divergence4 (U : TensorField) (b : Four) : Scalar := ∑ a, der4 a (coeff U a b)

def pairField (e b : Triplet) : TensorField := fun p => lowered (eval3 e p) (eval3 b p)

def field (F : Frame) (D B : Triplet) := pairField (apply3 F.G D) B

def upper (F : Frame) (l : Scalar) (U : TensorField) : TensorField := fun p =>
  densitize (spacetime (l p) (F.Z p)) (inverse (l p) (F.Z p) (F.W p)) (U p)

def densityCurrent (ρ : Scalar) (j : Triplet) : Four → Scalar
  | inl _ => ρ
  | inr i => j i

theorem upper_eq (F : Frame) (D B : Triplet) {l : Scalar} (hl : ∀ p, l p ≠ 0) :
    upper F l (field F D B) = pairField (-D) (apply3 F.G B) := by
  funext p
  rw [upper,field,pairField,pairField,eval_apply3,eval_apply3]
  exact density_field (F.inv p) (hl p) _ _

theorem pair_00 (e b) : coeff (pairField e b) timeIdx timeIdx = 0 := rfl
theorem pair_0i (e b i) : coeff (pairField e b) timeIdx (spaceIdx i) = e i := rfl
theorem pair_i0 (e b i) : coeff (pairField e b) (spaceIdx i) timeIdx = -e i := rfl

theorem pair_ii (e b i) : coeff (pairField e b) (spaceIdx i) (spaceIdx i) = 0 := by
  funext p
  rw [coeff,pairField,space_space]
  fin_cases i <;> simp [unit,cross_apply]

theorem pair_next (e b) (i : Index) :
    coeff (pairField e b) (spaceIdx (i+1)) (spaceIdx i) = b (i+2) := by
  funext p
  rw [coeff,pairField,space_space]
  fin_cases i <;> simp [unit,cross_apply,eval3,
    show (2:Index)+1=0 from rfl,show (2:Index)+2=1 from rfl,
    show (1:Index)+2=0 from rfl,show (1:Index)+1=2 from rfl]

theorem pair_prev (e b) (i : Index) :
    coeff (pairField e b) (spaceIdx (i+2)) (spaceIdx i) = -b (i+1) := by
  funext p
  rw [coeff,pairField,space_space]
  fin_cases i <;> simp [unit,cross_apply,eval3,
    show (2:Index)+1=0 from rfl,show (2:Index)+2=1 from rfl,
    show (1:Index)+2=0 from rfl,show (1:Index)+1=2 from rfl]

theorem div_time (D b : Triplet) :
    divergence4 (pairField (-D) b) timeIdx = div D := by
  rw [divergence4,Fintype.sum_sum_type,Fintype.sum_unique]
  change dir T (coeff _ timeIdx timeIdx) +
    ∑ i, dir (axis i) (coeff _ (spaceIdx i) timeIdx) = _
  simp only [pair_00,pair_i0,dir_null,Pi.neg_apply,neg_neg,zero_add]
  rfl

theorem div_space (D b : Triplet) (i : Index) :
    divergence4 (pairField (-D) b) (spaceIdx i) = -dir T (D i) + rot b i := by
  rw [divergence4,Fintype.sum_sum_type,Fintype.sum_unique]
  change dir T (coeff _ timeIdx (spaceIdx i)) +
    ∑ k, dir (axis k) (coeff _ (spaceIdx k) (spaceIdx i)) = _
  rw [cycle _ i,pair_0i,pair_ii,pair_next,pair_prev,dir_null,zero_add,
    dir_opp,Pi.neg_apply,dir_opp]
  funext p
  simp only [rot,Pi.add_apply,Pi.neg_apply]
  ring


def Inhomogeneous (F : Frame) (l : Scalar) (j : Triplet) (ρ : Scalar) (U : TensorField) :=
  ∀ a, divergence4 (upper F l U) a = densityCurrent ρ j a

theorem source_iff (F : Frame) (D B j : Triplet) (ρ : Scalar)
    {l : Scalar} (hl : ∀ p, l p ≠ 0) :
    Inhomogeneous F l j ρ (field F D B) ↔
      div D = ρ ∧ diff T D = rot (apply3 F.G B) - j := by
  unfold Inhomogeneous
  rw [upper_eq F D B hl]
  constructor
  · intro h
    refine ⟨(div_time _ _).symm.trans (h timeIdx),?_⟩
    funext i
    have e := h (spaceIdx i)
    rw [div_space] at e
    change -dir T (D i) + _ = j i at e
    change dir T (D i) = _ - _
    rw [← e]
    abel
  rintro ⟨h,k⟩ (a|i)
  · cases a; exact (div_time _ _).trans h
  change divergence4 _ (spaceIdx i) = j i
  have e : dir T (D i) = rot (apply3 F.G B) i - j i := congrFun k i
  rw [div_space,e]
  abel

end
end Theory.CurvedMaxwell
