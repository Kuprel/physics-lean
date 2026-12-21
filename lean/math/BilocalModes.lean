import math.BilocalTower
import math.CylinderSinglet

/-!
# An exact energy ladder inside the finite-colour cylinder

At zero radial parameter the one-particle packet has unit norm and
energy one. Its kth repeated singlet has energy 2k. The argument
uses the independent kernels of the two spaces and their actual flows.
-/
namespace Theory.BilocalSource
noncomputable section
set_option autoImplicit false
open SingletMinor SingletFamilies SingletClusters PairRemoval
open SingletLoops CyclicIsometry PacketFamily
open scoped InnerProductSpace

variable {D k : ℕ} {I H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {x : I → H} {f : Prep I → K} {t : ℂ}

theorem ray_kernel (t r : ℂ) (p : Slots k → H) (v : H) :
    kernel t p (fun _ => r • v) = r^(2*k) * kernel t p (fun _ => v) := by
  rw [kernel,kernel,mul_left_comm,series,series]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [value,propagator,inner_smul_right,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Legs,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_comm k 2,mul_left_comm]

theorem ray (v : Realizes t x f) (p : Total f) {i j : I} {r : ℂ}
    (e : x j = r • x i) (k : ℕ) :
    f (tower j k) = r^(2*k) • f (tower i k) := by
  apply sub_eq_zero.mp
  apply p
  rintro ⟨l,y⟩
  rw [inner_sub_right,inner_smul_right,tower,tower]
  by_cases h : l = k
  · subst l
    rw [v.same,v.same]
    simp only [Function.comp_def,e]
    exact sub_eq_zero.mpr (ray_kernel _ _ _ _)
  rw [v.distinct _ _ h,v.distinct _ _ h,mul_zero,sub_self]

theorem unit (v : Realizes t x f) (i : I) : ‖f (tower i 0)‖ = 1 := by
  have h : ⟪f (tower i 0),f (tower i 0)⟫_ℂ = 1 := by
    rw [tower_inner v]
    simp [pairFactor]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),h]
  simp

variable {α : Act I} [CompleteSpace K]

theorem rotated (v : Realizes (D:ℂ)⁻¹ x f) (s : Stationary (SingletFamilies.time α) f)
    {i : I} {a : ℝ} {r : ℂ} (e : x (α.change a i) = r • x i) (k : ℕ) :
    (flow s).U a (state f (tower i k)) = (r^2)^k • state f (tower i k) := by
  rw [flow_state,← pow_mul]
  exact ray (realize_space v) (total _) e k

end
end Theory.BilocalSource

namespace Theory.Cylinder.Singlet
noncomputable section
set_option autoImplicit false
open AdSFive EventGeometry.Feedback
open scoped InnerProductSpace

def ground (p : Sphere) : Point := (0,⟨0,by simp,p⟩)

theorem ground_unit (p : Sphere) : ⟪field (ground p),field (ground p)⟫_ℂ = 1 := by
  rw [propagation]
  simp [ground,Cylinder.kernel,ratio,drift,phase]

theorem ground_phase (p : Sphere) (a : ℝ) :
    field (shift.change a (ground p)) = phase a • field (ground p) := by
  have h (t : ℝ) : drift t (ground p).2 = (ground p).2 := by simp [drift,ground]
  simp only [field,shift,h]
  change phase (a+0) • _ = phase a • phase 0 • _
  rw [add_zero,show phase 0 = 1 by simp [phase],one_smul]

end
end Theory.Cylinder.Singlet
