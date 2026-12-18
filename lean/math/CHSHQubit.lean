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

def half : ℂ := 1/2

theorem half_norm : ‖half‖ = (1:ℝ)/2 := by simp [half]

def swap (A : Side H) : H →ₗᵢ[ℂ] Bit H where
  toFun v := pair (half • (v+A.Z v)) (half • A.X (v-A.Z v))
  map_add' v w := by apply ext <;> simp <;> module
  map_smul' d v := by apply ext <;> simp <;> module
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pair (half • (v+A.Z v)) (half • A.X (v-A.Z v))‖^2 = _
    rw [sq_pair,norm_smul,norm_smul,A.X.norm_map,mul_pow,mul_pow,norm_add_sq (𝕜 := ℂ),
      norm_sub_sq (𝕜 := ℂ),half_norm,A.Z.norm_map]
    ring

theorem swap_apply (A : Side H) (v : H) :
    swap A v = pair (half • (v+A.Z v)) (half • A.X (v-A.Z v)) := rfl

theorem swap_z (A : Side H) (v : H) : swap A (A.Z v) = zGate (swap A v) := by
  apply ext <;> simp [swap_apply,z_apply,A.zz] <;> module

theorem swap_x (A : Side H) (v : H) :
    ‖swap A (A.X v) - xGate (swap A v)‖ ≤ ‖anti A v‖ := by
  have e : swap A (A.X v) - xGate (swap A v) =
      pair (half • anti A v) (-half • A.X (anti A v)) := by
    apply ext <;> simp [swap_apply,x_apply,anti,A.xx] <;> module
  rw [e]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq_pair,norm_smul,norm_smul,norm_neg,half_norm,A.X.norm_map]
  nlinarith [sq_nonneg ‖anti A v‖]

end
end Theory.Rigidity
