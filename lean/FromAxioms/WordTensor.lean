import FromAxioms.FockSlices
import FromAxioms.Stone

/-!
# Elementary tensors in the Hilbert sum of all word lengths

No exchange condition is imposed yet. The tensor of the empty list is
the vacuum and the inner product factors on tensors of equal lengths.
-/

namespace FromAxioms.WordTensor
noncomputable section
open DiagonalEnergy ExchangeSpace FockSlices
open scoped InnerProductSpace ComplexConjugate

variable {M : Type*}

def bilinear : Space M →L[ℂ] Full M →L[ℂ] Full M := by
  let B : Space M →ₗ[ℂ] Full M →L[ℂ] Full M := {
    toFun := prepend
    map_add' u v := by
      apply ContinuousLinearMap.ext
      intro f
      apply lp.ext
      funext w
      change front (u+v) f w = front u f w + front v f w
      cases w <;> simp [front, add_mul]
    map_smul' c v := by
      apply ContinuousLinearMap.ext
      intro f
      apply lp.ext
      funext w
      change front (c • v) f w = c * front v f w
      cases w <;> simp [front, mul_assoc] }
  exact B.mkContinuous 1 fun v => by
    rw [one_mul]
    exact (B v).opNorm_le_bound (norm_nonneg _) (fun x => (norm_front v x).le)

theorem product (v w : Space M) (x y : Full M) :
    ⟪prepend v x, prepend w y⟫_ℂ = ⟪v,w⟫_ℂ * ⟪x,y⟫_ℂ := by
  have h := slice_inner (extend v x) (extend w y) (.inl rfl)
  refine h.unique (((lp.hasSum_inner (𝕜 := ℂ) v w).mul_right ⟪x,y⟫_ℂ).congr_fun fun i => ?_)
  rw [front_slice, front_slice, inner_smul_left, inner_smul_right, RCLike.inner_apply']
  ring

open scoped Classical in
def tensor : List (Space M) → Full M
  | [] => ket [] 1
  | x :: xs => prepend x (tensor xs)

theorem vacuum (M : Type*) : tensor (M := M) [] [] = 1 := by
  classical
  simp [tensor, ket]

theorem eval_cons (v : Space M) (l : List (Space M)) (i : M) (w : List M) :
    tensor (v::l) (i::w) = v i * tensor l w := by
  rw [tensor]
  rfl

theorem length_support (l : List (Space M)) (w : List M) (h : w.length ≠ l.length) :
    tensor l w = 0 := by
  classical
  induction l generalizing w with
  | nil =>
    rw [tensor]
    exact lp.single_apply_ne _ _ _ (fun e => h (congrArg List.length e))
  | cons v l ih =>
    cases w with
    | nil => rw [tensor]; rfl
    | cons i w => rw [eval_cons, ih w (by simpa using h), mul_zero]

theorem coordinates [DecidableEq M] (w : List M) :
    tensor (w.map (fun i => ket i 1)) = ket w 1 := by
  induction w with
  | nil => rw [List.map_nil, tensor]; rfl
  | cons i w ih =>
    rw [List.map_cons]
    apply lp.ext
    funext z
    cases z with
    | nil =>
      rw [tensor, ket, ket, lp.single_apply_ne _ _ _ (by simp)]
      rfl
    | cons j z =>
      rw [eval_cons, ih]
      by_cases h : j = i
      · subst j
        by_cases hw : z = w
        · subst z; simp [ket]
        simp [ket, Pi.single_eq_of_ne hw, Pi.single_eq_of_ne
          (show i::z ≠ i::w by simp [hw])]
      simp [ket, Pi.single_eq_of_ne h, Pi.single_eq_of_ne
        (show j::z ≠ i::w by simp [h])]

theorem total (M : Type*) : CyclicIsometry.Total (tensor (M := M)) := by
  classical
  intro f h
  apply lp.ext
  funext w
  have e := h (w.map (fun i => ket i 1))
  rw [coordinates] at e
  simpa [ket, lp.inner_single_left, RCLike.inner_apply] using e

theorem gram (U : Space M ≃ₗᵢ[ℂ] Space M) (l r : List (Space M)) :
    ⟪tensor l, tensor r⟫_ℂ = ⟪tensor (l.map U), tensor (r.map U)⟫_ℂ := by
  classical
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons v r =>
      simp only [List.map_nil, List.map_cons, tensor, ket, lp.inner_single_left]
      rfl
  | cons v l ih =>
    cases r with
    | nil =>
      simp only [List.map_nil, List.map_cons, tensor, ket, lp.inner_single_right]
      rfl
    | cons w r =>
      rw [List.map_cons, List.map_cons, tensor, tensor, tensor, tensor, product, product,
        U.inner_map_map, ih r]

end
end FromAxioms.WordTensor
