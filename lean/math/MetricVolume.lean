import math.Curvature

/-!
# Computing the volume derivative

Lift each function to its value and its derivative in the dual numbers.
Taking determinants there proves Jacobi's formula for an arbitrary
derivation. The orientation sign is constant, so the same calculation
applies to either signature.
-/
namespace Theory.MetricDeterminant
noncomputable section
open Matrix Curvature TrivSqZeroExt
variable {A : Type*} [CommRing A] [Algebra ℝ A]
  (T : Derivation ℝ A A)

def jet : A →+* TrivSqZeroExt A A where
  toFun x := inl x + inr (T x)
  map_zero' := by simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;> simp [Derivation.leibniz,MulOpposite.smul_eq_mul_unop]
    ring

variable {n : ℕ}

theorem jacobi {g q : Matrix (Fin n) (Fin n) A} (hi : g*q = 1) :
    T g.det = g.det * (q * dMat T g).trace := by
  let f := inlHom A A
  let t := (inr (1 : A) : TrivSqZeroExt A A)
  have ht : t^2 = 0 := by rw [sq]; exact inr_mul_inr A _ _
  have hj : (jet T).mapMatrix g = f.mapMatrix g + t • f.mapMatrix (dMat T g) := by
    refine Matrix.ext fun i j => ?_
    change (inl (g i j) + inr (T (g i j)) : TrivSqZeroExt A A) =
      inl (g i j) + inr (1 : A) * inl (T (g i j))
    rw [mul_comm (inr (1 : A)),inl_mul_inr,smul_eq_mul,mul_one]
  have ms (X Y : Matrix (Fin n) (Fin n) (TrivSqZeroExt A A)) : X * (t • Y) = t • (X * Y) := by
    refine Matrix.ext fun i j => ?_
    change ∑ k, X i k * (t * Y k j) = t * ∑ k, X i k * Y k j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  have hf : (jet T).mapMatrix g =
      f.mapMatrix g * (1 + t • f.mapMatrix (q * dMat T g)) := by
    rw [hj,mul_add,ms,mul_one,← map_mul,← Matrix.mul_assoc,hi,one_mul]
  have tr (M : Matrix (Fin n) (Fin n) A) : (f.mapMatrix M).trace = f M.trace := by
    simp [Matrix.trace,RingHom.mapMatrix_apply]
  have he := (jet T).map_det g
  rw [hf,det_mul,← f.map_det,det_one_add_smul,ht,mul_zero,add_zero,tr] at he
  have hs := congrArg TrivSqZeroExt.snd he
  simpa [jet,f,t,MulOpposite.smul_eq_mul_unop] using hs

theorem rate {g q M : Matrix (Fin n) (Fin n) A} (hi : g*q = 1)
    (hp : dMat T g = Mᵀ * g + g * M) {v : A}
    (hu : IsUnit v) (hv : v^2 = g.det ∨ v^2 = -g.det) : T v = M.trace * v := by
  have hd := jacobi T hi
  rw [hp,mul_add,← Matrix.mul_assoc q g,inverse_left g q hi,one_mul,trace_add,
    ← Matrix.mul_assoc,trace_mul_comm _ g,← Matrix.mul_assoc,hi,one_mul,trace_transpose] at hd
  have hs : T (v^2) = v^2 * (M.trace + M.trace) := by
    rcases hv with hv|hv
    · rw [hv,hd]
    · rw [hv,map_neg,hd,neg_mul]
  rw [sq,Derivation.leibniz,smul_eq_mul] at hs
  apply sub_eq_zero.mp
  apply eq_zero_of_eq_neg
  apply hu.mul_left_cancel
  linear_combination hs

end
end Theory.MetricDeterminant
