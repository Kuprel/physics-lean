import math.CHSHAnticommutator

/-!
# A single qubit extraction isometry and its measurement errors
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

abbrev Bit (H : Type*) := WithLp 2 (H × H)
abbrev Bits (H : Type*) := Bit (Bit H)

variable {H K : Type*}

def pair (x y : H) : Bit H := WithLp.toLp 2 (x,y)

@[simp] theorem fst_pair (x y : H) : (pair x y).fst = x := rfl
@[simp] theorem snd_pair (x y : H) : (pair x y).snd = y := rfl

theorem ext {x y : Bit H} (a : x.fst = y.fst) (b : x.snd = y.snd) : x = y :=
  congrArg (fun p : H × H => WithLp.toLp 2 p) (Prod.ext a b)

variable [NormedAddCommGroup H] [NormedAddCommGroup K]

theorem sq_pair (x y : H) : ‖pair x y‖^2 = ‖x‖^2 + ‖y‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

@[simp] theorem fst_add (x y : Bit H) : (x+y).fst = x.fst+y.fst := rfl
@[simp] theorem snd_add (x y : Bit H) : (x+y).snd = x.snd+y.snd := rfl
@[simp] theorem fst_sub (x y : Bit H) : (x-y).fst = x.fst-y.fst := rfl
@[simp] theorem snd_sub (x y : Bit H) : (x-y).snd = x.snd-y.snd := rfl
@[simp] theorem fst_neg (x : Bit H) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : Bit H) : (-x).snd = -x.snd := rfl
variable [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]

@[simp] theorem fst_smul (d : ℂ) (x : Bit H) : (d • x).fst = d • x.fst := rfl
@[simp] theorem snd_smul (d : ℂ) (x : Bit H) : (d • x).snd = d • x.snd := rfl

def both (T : H →ₗᵢ[ℂ] K) : Bit H →ₗᵢ[ℂ] Bit K where
  toFun u := pair (T u.fst) (T u.snd)
  map_add' x y := by apply ext <;> simp
  map_smul' d x := by apply ext <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pair (T x.fst) (T x.snd)‖^2 = _
    rw [sq_pair,T.norm_map,T.norm_map,WithLp.prod_norm_sq_eq_of_L2]

theorem both_apply (T : H →ₗᵢ[ℂ] K) (u : Bit H) :
    both T u = pair (T u.fst) (T u.snd) := rfl

def zGate : Bit H →ₗᵢ[ℂ] Bit H where
  toFun u := pair u.fst (-u.snd)
  map_add' x y := by apply ext <;> simp [add_comm]
  map_smul' d x := by apply ext <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pair x.fst (-x.snd)‖^2 = _
    rw [sq_pair,norm_neg,WithLp.prod_norm_sq_eq_of_L2]

def xGate : Bit H →ₗᵢ[ℂ] Bit H where
  toFun u := pair u.snd u.fst
  map_add' x y := rfl
  map_smul' d x := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pair x.snd x.fst‖^2 = _
    rw [sq_pair,WithLp.prod_norm_sq_eq_of_L2,add_comm]

theorem z_apply (u : Bit H) : zGate u = pair u.fst (-u.snd) := rfl
theorem x_apply (u : Bit H) : xGate u = pair u.snd u.fst := rfl

end
end Theory.Rigidity
