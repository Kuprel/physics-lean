import math.PhotonReality

/-!
# The Poincaré action on Maxwell test functions

An inverse affine motion preserves Schwartz space. The same map on
each component followed by spinor congruence gives the unique action
preserving the rank-two pairing. It descends to ordinary frames.
-/
namespace Theory
noncomputable section
open SpinFrame SpinPoincare Matrix
open scoped SchwartzMap

namespace SpinPoincare

def frameMap (g : Lifted) : Four →L[ℝ] Four :=
  (Matrix.toLin' (spinFrames g.linear)).toContinuousLinearMap

theorem event_temperate (g : Lifted) : Function.HasTemperateGrowth (event g) :=
  (Function.HasTemperateGrowth.const (E := Four) g.shift).add (frameMap g).hasTemperateGrowth

theorem inverse_bound (g : Lifted) : AntilipschitzWith ‖frameMap g‖₊ (event g⁻¹) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have aux (p q : Four) : dist (event g p) (event g q) ≤ ‖frameMap g‖ * dist p q := by
    rw [event,event,dist_add_left]
    exact (frameMap g).lipschitzWith.dist_le_mul p q
  simpa only [← event_mul,mul_inv_cancel,event_one,coe_nnNorm] using aux (event g⁻¹ x) (event g⁻¹ y)

def pull (g : Lifted) : 𝓢(Four, ℂ) →L[ℂ] 𝓢(Four, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (event_temperate g⁻¹) (inverse_bound g)

theorem pull_eval (g : Lifted) (f : 𝓢(Four, ℂ)) (x : Four) :
    pull g f x = f (event g⁻¹ x) := rfl

end SpinPoincare

namespace MaxwellReadings

theorem spin_one (b : Bool) : spin 1 b = 1 := by
  change (if b then mat 1 else (mat 1).map (starRingEnd ℂ)) = _
  cases b <;> simp [mat_one]

theorem spin_mul (g h : Lifted) (b : Bool) : spin (g*h) b = spin g b * spin h b := by
  have lin : (g*h).linear = g.linear*h.linear := rfl
  cases b <;> ext i j <;> simp [spin,lin,mat_mul,Matrix.mul_apply]

def transportTest (g : Lifted) (f : Test) : Test :=
  fun b i j => ∑ l, ∑ k, (spin g⁻¹ b k i * spin g⁻¹ b l j) • pull g (f b k l)

theorem transport_matrix (g : Lifted) (f : Test) (b : Bool) (x : Four) :
    matrixAt (transportTest g f) b x =
      (spin g⁻¹ b)ᵀ * matrixAt f b (event g⁻¹ x) * spin g⁻¹ b := by
  ext i j
  simp only [matrixAt,of_apply,transportTest,_root_.sum_apply,_root_.smul_apply,
    pull_eval,smul_eq_mul,Matrix.mul_apply,Finset.sum_mul,transpose_apply]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _

theorem test_ext {f h : Test} (eq : ∀ b x, matrixAt f b x = matrixAt h b x) : f = h := by
  funext b i j
  exact SchwartzMap.ext fun x => congrArg (fun M : Mat => M i j) (eq b x)

theorem transport_one (f : Test) : transportTest 1 f = f := by
  apply test_ext
  intro b x
  simp [transport_matrix,spin_one,event_one]

theorem transport_mul (g h : Lifted) (f : Test) :
    transportTest (g*h) f = transportTest g (transportTest h f) := by
  apply test_ext
  intro b x
  simp only [transport_matrix,_root_.mul_inv_rev,spin_mul,transpose_mul,event_mul,Matrix.mul_assoc]

theorem transport_continuous (g : Lifted) : Continuous (transportTest g) := by
  unfold transportTest
  fun_prop

def transportEquiv (g : Lifted) : Test ≃ₗ[ℂ] Test where
  toFun := transportTest g
  invFun := transportTest g⁻¹
  left_inv f := by rw [← transport_mul,inv_mul_cancel,transport_one]
  right_inv f := by rw [← transport_mul,mul_inv_cancel,transport_one]
  map_add' f k := by
    funext b i j
    simp [transportTest,smul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext b i j
    simp only [transportTest,Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _

def testAction : Lifted →* (Test ≃ₗ[ℂ] Test) where
  toFun := transportEquiv
  map_one' := LinearEquiv.ext transport_one
  map_mul' g h := LinearEquiv.ext (transport_mul g h)

theorem covariant : CovariantTests testAction := by
  intro g f b x
  change (spin g b)ᵀ * matrixAt (transportTest g f) b (event g x) * spin g b = _
  have e : spin g⁻¹ b * spin g b = 1 := by rw [← spin_mul,inv_mul_cancel,spin_one]
  rw [transport_matrix,event_inverse,Matrix.mul_assoc _ _ (spin g b),
    Matrix.mul_assoc _ (spin g⁻¹ b),e,mul_one,← Matrix.mul_assoc,← transpose_mul,e,
    transpose_one,one_mul]

theorem action_iff {ρ : Lifted →* (Test ≃ₗ[ℂ] Test)} : CovariantTests ρ ↔ ρ = testAction := by
  refine ⟨fun h => ?_,by rintro rfl; exact covariant⟩
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro f
  apply test_ext
  intro b x
  have inv : ρ g⁻¹ (ρ g f) = f := by
    change (ρ g⁻¹ * ρ g) f = f
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  have eq := h g⁻¹ (ρ g f) b x
  rw [inv] at eq
  exact eq.symm.trans (transport_matrix g f b x).symm

theorem canonical_action : ∃! ρ : Lifted →* (Test ≃ₗ[ℂ] Test), CovariantTests ρ :=
  ⟨testAction,covariant,fun _ => action_iff.mp⟩

end MaxwellReadings
end
end Theory
