import math.CHSHQubit

/-!
# Two independent extractions on commuting sides
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def exchange : Bits H →ₗᵢ[ℂ] Bits H where
  toFun u := pair (pair u.fst.fst u.snd.fst) (pair u.fst.snd u.snd.snd)
  map_add' x y := rfl
  map_smul' d x := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pair (pair x.fst.fst x.snd.fst) (pair x.fst.snd x.snd.snd)‖^2 = _
    rw [sq_pair,sq_pair,sq_pair,WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    ring

theorem exchange_apply (u : Bits H) :
    exchange u = pair (pair u.fst.fst u.snd.fst) (pair u.fst.snd u.snd.snd) := rfl

end
end Theory.Rigidity
