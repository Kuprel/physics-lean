import math.OpticalCarrier
import math.MaxwellCovariant

/-!
# Realizing the optical coefficients on the spacetime chart
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff

abbrev Fn := ↥(SmoothFn 4)
abbrev Two := FieldOptics.SmoothForm 4
abbrev Affine := Fin 4 → FieldOptics.SmoothForm 4

def number : Four ≃ Fin 4 where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases timeIdx spaceIdx
  left_inv := by
    rintro (⟨⟩|i)
    · rfl
    exact Fin.cases_succ i
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    simp

theorem number_time : number timeIdx = 0 := rfl
theorem number_space (k) : number (spaceIdx k) = k.succ := rfl

def point : Event →L[ℝ] Pt 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => Fin.cons p.1 p.2
    map_add' := by
      intro a b
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      simp
    map_smul' := by
      intro r a
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      simp }

theorem point_apply (p : Event) : point p = Fin.cons p.1 p.2 := rfl

theorem point_basis (i) : point (basis4 i) = Pi.single (number i) 1 := by
  ext k
  rw [point_apply]
  cases i with
  | inl a =>
    cases a
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [basis4,T,show number (Sum.inl ()) = 0 from rfl]
  | inr j =>
    refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [basis4,axis,Pi.single_apply,show number (Sum.inr j) = j.succ from rfl]

def realize : Fn →ₐ[ℝ] Scalar where
  toFun u p := sample (point p) u
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

theorem regular (u) : ContDiff ℝ ∞ (realize u) := (smooth_contDiff u).comp point.contDiff

theorem partial_realize (i) (u) :
    der4 i (realize u) = realize (smoothD 4 (number i) u) := by
  funext p
  change fderiv ℝ (u.val ∘ point) p (basis4 i) =
    (smoothD 4 (number i) u).val (point p)
  rw [fderiv_comp p (smooth_differentiable u _) point.differentiableAt,point.hasFDerivAt.fderiv,
    ContinuousLinearMap.comp_apply,point_basis,smoothD_apply]

def tensor (F : Two) : TensorField := fun p =>
  of fun i j => realize (F (number i) (number j)) p

theorem tensor_smooth (F) : SmoothTensor (tensor F) := fun _ _ => regular _

theorem tensor_skew {F : Two} (h : Fᵀ = -F) (p) : (tensor F p)ᵀ = -tensor F p := by
  ext i j
  have e : F (number j) (number i) = -F (number i) (number j) :=
    congrArg (fun M : Two => M (number i) (number j)) h
  simp only [tensor,transpose_apply,of_apply,e,map_neg,Pi.neg_apply,Matrix.neg_apply]

theorem coeff_eq (F i j) :
    coeff (tensor F) i j = realize (F (number i) (number j)) := rfl

theorem tensor_mul (F H p) : tensor (F * H) p = tensor F p * tensor H p := by
  ext i j
  simp only [tensor,Matrix.mul_apply,of_apply,map_sum,map_mul,Finset.sum_apply,Pi.mul_apply]
  exact (number.sum_comp (fun k => realize (F (number i) k) p * realize (H k (number j)) p)).symm

theorem tensor_scale (u : Fn) (F p) :
    tensor (u • F) p = realize u p • tensor F p := by
  ext i j
  simp [tensor,smul_eq_mul]

theorem exterior_tensor (F : Two) (i j k) :
    CurvedMaxwell.exterior (tensor F) i j k =
    realize (FieldOptics.exterior (smoothD 4) F (number i) (number j) (number k)) := by
  rw [CurvedMaxwell.exterior,coeff_eq,coeff_eq,coeff_eq,partial_realize,
    partial_realize,partial_realize,FieldOptics.exterior,map_add,map_add]

theorem divergence_tensor (F : Two) (j) :
    divergence4 (tensor F) j =
    realize (∑ i, smoothD 4 i (F i (number j))) := by
  simp only [divergence4,coeff_eq,partial_realize,map_sum]
  exact number.sum_comp (fun i => realize (smoothD 4 i (F i (number j))))


end
end Theory.WKB
