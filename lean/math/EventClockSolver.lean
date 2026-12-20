import math.EventOneClock

/-!
# A three by three solver for the rotation

Stack all nine entries of the commutator. The Gram determinant tests
whether its three skew inputs have independent responses. Solving the
normal equations agrees with the abstract exact decoder on valid data.
-/
namespace Theory.EventGeometry.Orbital.Solver
noncomputable section
open Matrix JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator

abbrev Entries := Fin 3 × Fin 3

def pack (X : Mat) : Entries → ℝ := fun p => X p.1 p.2

def skew : Axis →ₗ[ℝ] Mat where
  toFun x := !![0,x 0,x 1; -x 0,0,x 2; -x 1,-x 2,0]
  map_add' := by
    intros;ext i j;fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' := by
    intros;ext i j;fin_cases i <;> fin_cases j <;> simp

def coords (Z : Mat) : Axis := ![Z 0 1,Z 0 2,Z 1 2]

theorem is_skew (x : Axis) : (skew x)ᵀ = -(skew x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

theorem left (x : Axis) : coords (skew x) = x := by
  funext i
  fin_cases i <;> rfl

theorem right {Z : Mat} (s : Zᵀ = -Z) : skew (coords Z) = Z := by
  have e (i j : Fin 3) : Z j i = -Z i j := congrArg (fun A : Mat => A i j) s
  have d (i : Fin 3) : Z i i = 0 := by linarith [e i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew,coords,d,e 0 1,e 0 2,e 1 2]

def action (B : Mat) : Axis →ₗ[ℝ] (Entries → ℝ) where
  toFun x := pack (B * skew x - skew x * B)
  map_add' := by
    intro x y
    rw [map_add,mul_add,add_mul,add_sub_add_comm]
    rfl
  map_smul' := by
    intro c x
    rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
    rfl

def design (B : Mat) := LinearMap.toMatrix' (action B)
def gram (B : Mat) : Mat := (design B)ᵀ * design B
def determinant (B : Mat) := B.det * (gram B).det

theorem kernel (B : Mat) (x : Axis) :
    gram B *ᵥ x = 0 ↔ B * skew x = skew x * B := by
  rw [gram,← Matrix.conjTranspose_eq_transpose_of_trivial,conjTranspose_mul_self_mulVec_eq_zero,
    design,LinearMap.toMatrix'_mulVec]
  change pack (B * skew x - skew x * B) = 0 ↔ _
  rw [← sub_eq_zero (a := B * skew x)]
  exact ⟨fun h => Matrix.ext fun i j => congrFun h (i,j),fun h => by rw [h]; rfl⟩

theorem rigid_iff (B : Mat) : Full.Rigid B ↔ IsUnit (gram B) := by
  rw [← mulVec_injective_iff_isUnit]
  constructor
  · intro h x y e
    have k := (kernel B (x-y)).mp (by rw [mulVec_sub,e,sub_self])
    have d := h _ (is_skew _) k
    apply sub_eq_zero.mp
    rw [← left (x-y),d]
    funext i
    fin_cases i <;> rfl
  · intro h Z s k
    have e := (kernel B (coords Z)).mpr (by rw [right s,k])
    have z := h (e.trans (mulVec_zero _).symm)
    rw [← right s,z,map_zero]

theorem test (p : Snapshot) : Full.Good p ↔ determinant p.1.B ≠ 0 := by
  rw [Full.Good,rigid_iff,determinant,mul_ne_zero_iff,isUnit_iff_isUnit_det,
    isUnit_iff_isUnit_det,isUnit_iff_ne_zero,isUnit_iff_ne_zero]

def solve (B V : Mat) := skew ((gram B)⁻¹ *ᵥ (design B)ᵀ *ᵥ pack V)

theorem solve_eq {p : Snapshot} {W : Mat} (g : Full.Good p) (d : Full.Solves p W) :
    solve p.1.B (p.2.B - p.1.A) = W := by
  have e : pack (p.2.B - p.1.A) = design p.1.B *ᵥ coords W := by
    rw [design,LinearMap.toMatrix'_mulVec]
    change _ = pack (p.1.B * skew (coords W) - skew (coords W) * p.1.B)
    rw [right d.1,d.2]
  have u := (isUnit_iff_isUnit_det _).mp ((rigid_iff _).mp g.2)
  rw [solve,e,mulVec_mulVec _ (design _)ᵀ,← gram,mulVec_mulVec,
    nonsing_inv_mul _ u,one_mulVec,right d.1]

end
end Theory.EventGeometry.Orbital.Solver
