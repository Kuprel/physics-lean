import math.MaxwellAtlas

/-!
# The flux bundle and the energy coordinates on each patch
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
open CauchyEvolution
abbrev Flux := Space × Space

def matrixEquiv (A : Mat) (h : A.det ≠ 0) : Space ≃ Space :=
  let k := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)
  Equiv.ofBijective (A *ᵥ ·) ⟨mulVec_injective_iff_isUnit.mpr k, mulVec_surjective_iff_isUnit.mpr k⟩

def transfer (A : Mat) (v : Flux) : Flux :=
  (orientation A • A.adjugate *ᵥ v.1, A.adjugate *ᵥ v.2)

theorem orientation_mul {A B : Mat} (h : A.det ≠ 0) (k : B.det ≠ 0) :
    orientation (A*B) = orientation A * orientation B := by
  have hn : (A*B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero h k
  apply mul_right_cancel₀ (abs_ne_zero.mpr hn)
  rw [orientation_spec,det_mul,abs_mul,mul_mul_mul_comm,orientation_spec,orientation_spec]

theorem transfer_mul {A B : Mat} (h : A.det ≠ 0) (k : B.det ≠ 0) (v : Flux) :
    transfer (A*B) v = transfer B (transfer A v) := by
  simp only [transfer,orientation_mul h k,adjugate_mul_distrib,mulVec_smul,
    mulVec_mulVec,smul_smul,mul_comm (orientation A)]

def fluxEquiv (A : Mat) (h : A.det ≠ 0) : Flux ≃ Flux :=
  let m := matrixEquiv A.adjugate (by rw [det_adjugate]; exact pow_ne_zero _ h)
  let n : Space ≃ Space := {
    toFun := fun u => orientation A • u
    invFun := fun u => orientation A • u
    left_inv := fun u => by simp only [smul_smul,sign_squared h (orientation_spec A),one_smul]
    right_inv := fun u => by simp only [smul_smul,sign_squared h (orientation_spec A),one_smul] }
  Equiv.prodCongr (m.trans n) m

theorem flux_apply (A : Mat) (h : A.det ≠ 0) (v) : fluxEquiv A h v = transfer A v := rfl

def sextetEquiv : Flux ≃ (Six → ℝ) where
  toFun v := Sum.elim v.1 v.2
  invFun y := (fun i => y (inl i),fun i => y (inr i))
  left_inv _ := rfl
  right_inv y := funext fun i => by cases i <;> rfl

def Frame.energy (F : Frame) (p : Event) : Flux ≃ (Six → ℝ) :=
  let z := matrixEquiv (F.Z p) (nonsingular (F.inv p))
  (Equiv.prodCongr z z).trans sextetEquiv


variable {X : Type} [MetricSpace X]

namespace Geometry
variable (G : Geometry X)

/-- The point itself selects the reference coordinates in its fiber.
No continuity of that selection is required. -/
def coord (i : X) (x : Space) : Flux ≃ Flux :=
  fluxEquiv (G.J i ((G.patch i).space.symm x) x) (G.invertible i _ x (G.covers _))

def read (i : X) (u : ℝ × X → Flux) (p : Event) : Flux :=
  G.coord i p.2 (u ((G.patch i).e.symm p))

def D (i : X) (u : ℝ × X → Flux) : Triplet := fun k p => (G.read i u p).1 k
def B (i : X) (u : ℝ × X → Flux) : Triplet := fun k p => (G.read i u p).2 k

theorem coord_change (i k x) (h : (G.patch i).space.symm x ∈ (G.patch k).space.source) (v) :
    G.coord i x v = transfer (G.J i k x) (G.coord k (G.φ i k x) v) := by
  simp only [coord,flux_apply]
  rw [show (G.patch k).space.symm (G.φ i k x) = (G.patch i).space.symm x from
    (G.patch k).space.left_inv h,G.cocycle i k _ x h (G.covers _)]
  have e : (G.patch k).space.symm (G.φ i k x) ∈
      (G.patch ((G.patch i).space.symm x)).space.source := by
    rw [show (G.patch k).space.symm (G.φ i k x) = (G.patch i).space.symm x from
      (G.patch k).space.left_inv h]
    exact G.covers _
  exact transfer_mul (G.invertible k _ _ e) (G.invertible i k _ h) v

theorem read_change (i k p) (h : (G.patch i).e.symm p ∈ (G.patch k).e.source) (u) :
    G.read i u p = transfer (G.J i k p.2) (G.read k u (liftSpace (G.φ i k) p)) := by
  rw [read,read,G.coord_change i k _ (((G.patch k).source _).mp h),
    show liftSpace (G.φ i k) p = _ from (G.patch i).lift_change (G.patch k) p,
    (G.patch k).e.left_inv h]
  rfl

def tensor (i) (u : ℝ × X → Flux) := field (G.patch i).F (G.D i u) (G.B i u)

theorem tensor_change (i k p) (h : (G.patch i).e.symm p ∈ (G.patch k).e.source) (u) :
    G.tensor i u p = (spacetimeJac (G.J i k p.2))ᵀ *
      G.tensor k u (liftSpace (G.φ i k) p) * spacetimeJac (G.J i k p.2) := by
  simp only [tensor,field,pairField,eval_apply3]
  have d : eval3 (G.D i u) p = orientation (G.J i k p.2) •
      (G.J i k p.2).adjugate *ᵥ eval3 (G.D k u) (liftSpace (G.φ i k) p) :=
    congrArg Prod.fst (G.read_change i k _ h u)
  have b : eval3 (G.B i u) p = (G.J i k p.2).adjugate *ᵥ
      eval3 (G.B k u) (liftSpace (G.φ i k) p) :=
    congrArg Prod.snd (G.read_change i k _ h u)
  rw [d,b]
  exact field_change ((G.patch i).F.inv p) ((G.patch k).F.inv _)
    (G.spatial i k p h) (orientation_spec _) _ _

theorem tensor_eq_iff (i p) (u v) : G.tensor i u p = G.tensor i v p ↔
    u ((G.patch i).e.symm p) = v ((G.patch i).e.symm p) := by
  rw [tensor,tensor,tensor_eq,← (G.coord i p.2).injective.eq_iff]
  exact Prod.ext_iff.symm

end Geometry


end
end Theory.CurvedMaxwell
