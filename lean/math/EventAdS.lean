import math.EventConformalChart
import math.AdSInducedMetric

/-!
# From a minimum-rank table to the AdS quadratic space

At a Lorentzian event the extremal rank is the boundary dimension plus
two. In that case the entire column space, equipped with its intrinsic
form, is linearly isometric to the ambient space of the AdS hyperboloid.
The construction works at every positive radius.
-/

namespace Theory.EventGeometry.Holography
noncomputable section
open Cone PoincareAdS Module Matrix

variable {E : Type*} {D : Table E} {p : E} {n : ℕ}

def split (n : ℕ) : Boundary (n+1) ≃ₗ[ℝ] Wave.Point n where
  toFun x := (x.1,x.2 0,fun i => x.2 i.succ)
  invFun x := (x.1,vecCons x.2.1 x.2.2)
  left_inv x := by
    refine Prod.ext rfl ?_
    funext i
    cases i using Fin.cases <;> simp
  right_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_eta (v : Boundary (n+1)) :
    Wave.minkowski n (split n v) (split n v) = eta v := by
  simp only [split,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    Wave.minkowski_eq,eta,squares,Fin.sum_univ_succ,← sq]
  ring

structure Minimal (D : Table E) (p : E) (n : ℕ) extends Frame D p where
  size_eq : rank D = dimension D p + 2
  basis : Boundary n ≃ₗ[ℝ] Tangent D p
  normalized_basis : ∀ v, toFrame.r.square (basis v) = eta v

theorem minimal (b : Balanced D) (h : FiniteRank D) (l : Lorentzian D p n)
    (eq : rank D = dimension D p + 2) : Nonempty (Minimal D p (n+1)) := by
  have g := l.metric
  obtain ⟨r,A,e⟩ := l
  have pos : 0 < dimension D p := by
    rw [dimension,← A.finrank_eq]
    simp only [Wave.Point,finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨a,ne⟩ := has_partner b g pos
  exact ⟨⟨⟨b,h,g,a,ne⟩,eq,(split n).trans A,fun v =>
    (e (split n v)).trans (split_eta v)⟩⟩

namespace Minimal
variable (M : Minimal D p n) {L : ℝ}

def embedSpace (L : ℝ) : Extended D p →ₗ[ℝ] Ambient n where
  toFun z := (⟨(L*z.1 + z.2.1/L)/2,(M.basis.symm z.2.2).1⟩,
    (L*z.1-z.2.1/L)/2,(M.basis.symm z.2.2).2)
  map_add' x y := by
    refine Prod.ext (Complex.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp <;> ring
  map_smul' a x := by
    refine Prod.ext (Complex.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp <;> ring

theorem light (L : ℝ) (z : Extended D p) :
    plus (M.embedSpace L z) = L*z.1 ∧ minus (M.embedSpace L z) = z.2.1/L ∧
    parallel (M.embedSpace L z) = M.basis.symm z.2.2 := by
  simp [embedSpace,plus,minus,parallel]
  constructor <;> ring

def spaceEquiv (hL : 0 < L) : Extended D p ≃ₗ[ℝ] Ambient n :=
  { M.embedSpace L with
    invFun := fun x => (plus x/L,L*minus x,M.basis (parallel x))
    left_inv := by
      intro z
      change (plus (M.embedSpace L z)/L,L*minus (M.embedSpace L z),
        M.basis (parallel (M.embedSpace L z))) = z
      obtain ⟨a,b,c⟩ := M.light L z
      simp only [a,b,c,LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> field_simp
    right_inv := by
      intro z
      obtain ⟨a,b,c⟩ := M.light L (plus z/L,L*minus z,M.basis (parallel z))
      change M.embedSpace L (plus z/L,L*minus z,M.basis (parallel z)) = z
      apply light_ext
      · rw [a]; field_simp
      · rw [b]; field_simp
      · rw [c,LinearEquiv.symm_apply_apply] }

def ambient (hL : 0 < L) : profiles D ≃ₗ[ℝ] Ambient n :=
  (M.equiv M.size_eq).symm.trans (M.spaceEquiv hL)

variable (hL : 0 < L)

theorem extend_image (z : Extended D p) : M.ambient hL (M.extend z) = M.embedSpace L z := by
  change M.embedSpace L ((M.equiv M.size_eq).symm ((M.equiv M.size_eq) z)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem isometry (z : profiles D) : quad (M.ambient hL z) = M.B z z := by
  obtain ⟨v,rfl⟩ := (M.equiv M.size_eq).surjective z
  change quad (M.ambient hL (M.extend v)) = M.B (M.extend v) (M.extend v)
  obtain ⟨a,b,c⟩ := M.light L v
  rw [M.extend_image hL,quad_light,a,b,c,← M.normalized_basis,LinearEquiv.apply_symm_apply,
    M.inner,M.square]
  field_simp
  ring

/-- This level set is defined directly in the span of the readings. -/
def Bulk (b : Balanced D) (L : ℝ) := {z : profiles D // form b z z = -L^2}

def bulk (pos : 0 < L) : Bulk M.balanced L ≃ ↥(hyperboloid n L) :=
  (M.ambient pos).toEquiv.subtypeEquiv (fun z => by
    change M.B z z = -L^2 ↔ quad (M.ambient pos z) = -L^2
    rw [M.isometry pos])

theorem boundary_null (x : E) : quad (M.ambient hL (point D x)) = 0 :=
  (M.isometry hL _).trans (null _ _)

theorem chord (x y : E) :
    quad (M.ambient hL (point D x) - M.ambient hL (point D y)) = D x y := by
  rw [← map_sub,M.isometry hL]
  exact separation _ x y

end Minimal
end
end Theory.EventGeometry.Holography
