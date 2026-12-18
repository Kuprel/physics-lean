import math.EinsteinJetTensor

/-!
# Coordinate invariance of the Einstein response

A linear coframe change acts in all four slots of the quadratic jet.
The Gram determinant proof on square jets extends by linearity. Cubic
changes of coordinates cancel in the Riemann tensor itself.
-/
namespace Theory.Lovelock
noncomputable section

def changeJet (L : V →ₗ[ℝ] V) : Jet →ₗ[ℝ] Jet where
  toFun q := ⟨transform L q,by
    constructor
    · intro a b c d
      unfold transform
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [q.property.1 i j k l,mul_comm (L (axis i) a) (L (axis j) b)]
    · intro a b c d
      unfold transform
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [q.property.2 i j k l]
      ring⟩
  map_add' q p := by
    ext a b c d
    simp [transform,mul_add,Finset.sum_add_distrib]
  map_smul' t q := by
    ext a b c d
    simp only [transform,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

theorem changeJet_square (L : V →ₗ[ℝ] V) (v w : V) :
    changeJet L (square v w) = square (L v) (L w) := by
  ext a b c d
  change transform L (square v w) a b c d = _
  simpa only [one_smul] using transform_square L 1 v w a b c d

theorem response_lorentz {L : V →ₗ[ℝ] V} (h : Lorentz L) (q : Jet) (x y : V) :
    response (changeJet L q) (L x) (L y) = response q x y := by
  let eval (u v : V) : Jet →ₗ[ℝ] ℝ :=
    { toFun := fun p => response p u v
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine jet_ext (L := ((eval (L x) (L y)).comp (changeJet L)).toContinuousLinearMap)
    (M := (eval x y).toContinuousLinearMap) ?_ q
  intro v w
  change response (changeJet L (square v w)) (L x) (L y) = response (square v w) x y
  rw [changeJet_square,response_lorentz_square h]

theorem response_cubic (q p : Jet) (C : Array4) (hc : Cubic C)
    (e : ∀ a b c d, p.val a b c d = q.val a b c d + C a b c d + C b a c d) :
    response p = response q := by
  apply tensor_ext_axes
  intro i j
  simp only [response_axes,einstein,scalar,ricci,cubic_cancellation q p C hc e]

theorem response_coordinate (q p : Jet) (L : V →ₗ[ℝ] V) (h : Lorentz L)
    (C : Array4) (hc : Cubic C)
    (e : ∀ a b c d, p.val a b c d = transform L q a b c d + C a b c d + C b a c d)
    (x y : V) : response p (L x) (L y) = response q x y := by
  rw [response_cubic (changeJet L q) p C hc e,response_lorentz h]

theorem response_conserved (r : Idx → Jet) (hr : Third r) (x : V) :
    ∑ i, response (r i) x (axis i) = 0 := by
  rw [← axis_sum x]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,response_axes]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [mul_assoc,← Finset.mul_sum,jet_conservation hr,mul_zero]

end
end Theory.Lovelock
