import math.EventBulkProfile
import math.EventAdSBoundary

/-!
# Scalar profiles fixed by event columns

Transfer the measured bilinear form to the finite dimensional ambient
space. At a column the defining linear functional reads exactly half
the measured contrast. At a point of the negative level set its power
satisfies the wave equation, wherever the functional is positive.
-/
namespace Theory.EventGeometry.Holography.Minimal
noncomputable section
open Cone PoincareAdS Module LinearMap Quadric

variable {E : Type*} {D : Table E} {p : E} {n : ℕ} (M : Minimal D p n)
  {L : ℝ} (hL : 0 < L)

def pairing : LinearMap.BilinForm ℝ (Ambient n) :=
  LinearMap.BilinForm.congr (M.ambient hL) (form M.balanced)

theorem pairing_symm : (M.pairing hL).IsSymm := by
  constructor
  intro x y
  exact (symm M.balanced).eq _ _

theorem pairing_nd : (M.pairing hL).Nondegenerate :=
  (nondegenerate M.balanced).congr _

theorem pairing_quad (x : Ambient n) : M.pairing hL x x = quad x := by
  obtain ⟨z,rfl⟩ := (M.ambient hL).surjective x
  rw [pairing,LinearMap.BilinForm.congr_apply,LinearEquiv.symm_apply_apply,M.isometry hL]
  rfl

def seed (x : E) := -(M.ambient hL (point D x))

theorem measured (x y : E) :
    M.pairing hL (M.seed hL x) (M.ambient hL (point D y)) = D x y/2 := by
  rw [seed,map_neg,LinearMap.neg_apply,pairing,LinearMap.BilinForm.congr_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,Cone.gram]
  ring

theorem column_eigen (x : E) (z : Ambient n) (g : z ∈ hyperboloid n L)
    (k : 0 < M.pairing hL (M.seed hL x) z) (Δ : ℝ) :
    let f := power (M.pairing hL) (M.seed hL x) (-Δ)
    wave (M.pairing_nd hL) L f z = Δ*(Δ-(n+1:ℝ))/L^2 * f z := by
  have a : M.pairing hL z z = -L^2 := (M.pairing_quad hL z).trans g
  have b : M.pairing hL (M.seed hL x) (M.seed hL x) = 0 := by
    rw [seed,map_neg,map_neg,LinearMap.neg_apply,neg_neg,M.pairing_quad,M.boundary_null hL]
  have e : (finrank ℝ (Ambient n):ℝ)-2 = n+1 := by
    simp only [Ambient,Space,Along,finrank_prod,Complex.finrank_real_complex,finrank_self,
      finrank_pi,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  rw [← e]
  exact eigen (M.pairing_nd hL) (M.pairing_symm hL) hL a b k Δ

end
end Theory.EventGeometry.Holography.Minimal
