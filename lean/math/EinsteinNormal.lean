import math.EinsteinCalibration
import math.EinsteinGeometry

/-!
# Relating the local classification to curvature computed from a metric

An algebra homomorphism plays the role of a point. In an orthonormal
frame with zero first metric derivatives, direct evaluation of the
Levi-Civita curvature gives precisely the tensor on normal Taylor data.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix FirstOrderAction Lovelock

variable {A : Type*} [CommRing A] [Algebra ℝ A]

def jetAt (P : Patch 4 A) (x : A →ₐ[ℝ] ℝ) : Lovelock.Jet :=
  ⟨fun i j k l => x (P.δ k (P.δ l (P.g i j))),by
    have hs : P.g.IsSymm := P.symm
    exact ⟨fun i j k l => by dsimp; rw [hs.apply j i],
      fun _ _ k l => by dsimp; rw [P.commute k l]⟩⟩

def thirdAt (P : Patch 4 A) (x : A →ₐ[ℝ] ℝ) (u : Idx) : Lovelock.Jet :=
  ⟨fun i j k l => x (P.δ u (P.δ k (P.δ l (P.g i j)))),by
    have hs : P.g.IsSymm := P.symm
    exact ⟨fun i j k l => by dsimp; rw [hs.apply j i],
      fun _ _ k l => by dsimp; rw [P.commute k l]⟩⟩

theorem third_symmetry (P : Patch 4 A) (x : A →ₐ[ℝ] ℝ) : Third (thirdAt P x) := by
  intro u a b c d
  dsimp [thirdAt]
  rw [P.commute u c,P.commute u d,P.commute c d]

structure NormalAt (P : Patch 4 A) (x : A →ₐ[ℝ] ℝ) : Prop where
  metric : ∀ i j, x (P.g i j) = eta i j
  stationary : ∀ k i j, x (P.δ k (P.g i j)) = 0

namespace NormalAt
variable {P : Patch 4 A} {x : A →ₐ[ℝ] ℝ} (h : NormalAt P x)
include h

theorem connection_zero (d i j : Idx) : x (P.connection d i j) = 0 := by
  simp [Patch.connection,Curvature.leviCivita,map_sum,h.stationary]

theorem inverse (i j : Idx) : x (P.inv i j) = eta i j := by
  have e := congrArg x (congrArg (fun B => B i j) P.right)
  simp only [Matrix.mul_apply,map_sum,map_mul,h.metric,eta,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Matrix.one_apply,apply_ite x,map_one,map_zero] at e
  calc
    _ = sign i * (sign i * x (P.inv i j)) := by rw [← mul_assoc,sign_sq,one_mul]
    _ = _ := by rw [e]; simp [eta,mul_ite]

theorem product_zero (c d a b : Idx) : x (((P.connection c)ᵀ * P.g * P.connection d) a b) = 0 := by
  simp [Matrix.mul_apply,map_sum,h.connection_zero]

theorem riemann (a b c d : Idx) :
    x ((P.g * Curvature.curvature P.δ P.connection c d) a b) =
      Lovelock.riemann (jetAt P x) a b c d := by
  rw [Curvature.lowered_curvature_formula _ _ _ P.commute P.symm P.torsion P.compatible,
    Matrix.sub_apply,map_add,map_sub,h.product_zero,h.product_zero,sub_self,add_zero,
    Lovelock.riemann_formula]
  simp only [jetAt,map_smul,map_add,map_sub,smul_eq_mul]
  ring

theorem ricci (j l : Idx) : x (P.Ric j l) = Lovelock.ricci (jetAt P x) j l := by
  rw [Patch.Ric,Curvature.ricci_eq_sum_lowered _ _ _ _ P.right]
  simp [map_sum,h.inverse,h.riemann,eta,ite_mul,Lovelock.ricci]

theorem scalar : x P.R = Lovelock.scalar (jetAt P x) := by
  change x (∑ j, ∑ l, P.inv j l * P.Ric j l) = _
  simp [map_sum,h.inverse,h.ricci,eta,ite_mul,Lovelock.scalar]

theorem einstein (j l : Idx) : x (P.G j l) = Lovelock.einstein (jetAt P x) j l := by
  change x ((P.Ric - ((1/2 : ℝ) • P.R) • P.g) j l) = _
  rw [Matrix.sub_apply,Matrix.smul_apply,map_sub,h.ricci,smul_eq_mul,map_mul,map_smul,
    h.scalar,h.metric,Lovelock.einstein,smul_eq_mul]
  ring

theorem classification (T : Lovelock.Natural) (i j : Idx) :
    T.components (jetAt P x) i j = x ((T.offset • P.g + T.slope • P.G) i j) := by
  rw [T.calibrated,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,map_add,map_smul,
    map_smul,h.metric,h.einstein,smul_eq_mul,smul_eq_mul]

theorem normalized (T : Lovelock.Natural) (hb : T.slope ≠ 0) (S : Mat 4 A) :
    (∀ i j, T.components (jetAt P x) i j = x (S i j)) ↔
      ∀ i j, x ((P.G + (T.offset / T.slope) • P.g) i j) = T.slope⁻¹ * x (S i j) := by
  have w := T.standard_form hb (jetAt P x) (fun i j => x (S i j))
  simpa only [funext_iff,Matrix.add_apply,Matrix.smul_apply,map_add,map_smul,
    h.einstein,h.metric,smul_eq_mul] using w

end NormalAt
end
end Theory.EinsteinGeometry
