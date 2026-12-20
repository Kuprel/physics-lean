import math.BMNFourAlgebra
import math.BMNFourRing

/-!
# A fourth-order residual against the unexpanded rational level
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Matrix
variable {J n : ℕ} {g x : ℝ}

def residual (J : ℕ) (β δ t p x : ℝ) :=
  let k := front J x
  lead t p • near J t p x + narrow t p k • step J + wide t p k • step₂ J +
    (edgeSize p k/8) • step₃ J +
    nextSize t p k • (second J *ᵥ step J + t • (third J *ᵥ step J)) +
    operator J β δ *ᵥ wave J t p x

theorem unpack (J : ℕ) (β δ t : ℝ) (u : Line J) :
    (model J β δ).regular t *ᵥ u = first J *ᵥ u + t • (second J *ᵥ u) +
      t^2 • (third J *ᵥ u) + t^3 • (operator J β δ *ᵥ u) := by
  simp only [Model.regular,Model.cubicMatrix,model,zero_smul,add_zero,add_mulVec,smul_mulVec]

theorem wave_residual (hJ : 3 ≤ J) (t p x β δ : ℝ)
    (d : TraceData (near J t p x) (bulkRate t p) t (edgeSize p (front J x))
      (trace t p (front J x))) :
    (model J β δ).regular t *ᵥ wave J t p x - p • wave J t p x =
      t^3 • residual J β δ t p x := by
  have c := collect_terms (near J t p x) (step J) (step₂ J) (step₃ J) t p (front J x)
  dsimp only at c
  rw [unpack,residual,smul_add (t^3),smul_add (t^3),← c]
  simp only [wave,mulVec_add,mulVec_smul,d.act,d.second_action,d.third_action hJ,
    show first J *ᵥ step J = step₂ J from rfl]
  module

theorem exact_residual (hJ : 3 ≤ J) (hg : 0 < g) (s : Bethe.Solution J n g 0 x) (β δ : ℝ) :
    let t := factor J*g
    let p := slope J g x
    (model J β δ).total t *ᵥ wave J t p x - Bethe.excess J g x • wave J t p x =
      t^4 • residual J β δ t p x := by
  dsimp only
  rw [Model.total,smul_mulVec,← scaled (by omega : 0 < J) hg,
    ← smul_smul (factor J*g),← smul_sub,wave_residual hJ _ _ _ _ _ (near_data (by omega) hg s),
    smul_smul,← pow_succ']

end
end Theory.PlaneWave.FourLoop
