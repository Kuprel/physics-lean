import math.FlatConnection

/-!
# Einstein tensor for the flat expanding metric
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

open Curvature Matrix

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable {δ : Fin 4 → Derivation ℝ A A} {a b H K : A}

set_option maxHeartbeats 2500000 in
theorem ricci_formula (ha : TimeDerivative δ a (a*H)) (hh : TimeDerivative δ H K) :
    ricci δ (connection a H) =
      isotropic (-(3: A)*(K+H^2)) (a^2*(K+3*H^2)) := by
  unfold TimeDerivative at ha hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ricci, curvature, dMat, isotropic, connection, Matrix.mul_apply, Fin.sum_univ_four,
      Derivation.leibniz, Derivation.leibniz_pow, ha, hh] <;> ring

theorem scalar_formula (hi : a*b = 1)
    (ha : TimeDerivative δ a (a*H)) (hh : TimeDerivative δ H K) :
    Curvature.scalar δ (connection a H) (metric b) = 6*(K+2*H^2) := by
  have h2 : b^2 * a^2 = 1 := by rw [← mul_pow,mul_comm b,hi,one_pow]
  simp [Curvature.scalar, ricci_formula ha hh, metric, isotropic, Fin.sum_univ_four,
    ← mul_assoc, h2]
  ring

omit [Algebra ℝ A] in
def source (a H K L : A) : Tensor A :=
  isotropic (3*H^2-L) (a^2*(L-2*K-3*H^2))
/-- The diagonal source for the Einstein equation, including a scalar
multiple of the metric, follows by contraction of the connection. -/
theorem einstein_formula (hi : a*b = 1)
    (ha : TimeDerivative δ a (a*H)) (hh : TimeDerivative δ H K) (L : A) :
    einstein δ (leviCivita δ (metric a) (metric b)) (metric a) (metric b) + L • metric a =
      source a H K L := by
  have h6 (x : A) : (1/2 : ℝ) • (6*x) = 3*x := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℝ A) 6,
      ← map_mul, show (1/2:ℝ)*6 = 3 by norm_num, map_ofNat]
  rw [← connection_eq hi ha, einstein, ricci_formula ha hh, scalar_formula hi ha hh, h6]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [source, metric, isotropic, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply_eq]
    split <;> ring
  · simp [source, metric, isotropic, h]

theorem components {a H K L ρ p : ℝ} (ha : 0 < a) :
    source a H K L = isotropic ρ (a^2*p) ↔
      3*H^2 = ρ + L ∧ 2*K + 3*H^2 = L - p := by
  constructor
  · intro h
    have ht := congrArg (fun m : Tensor ℝ => m 0 0) h
    have hs := congrArg (fun m : Tensor ℝ => m 1 1) h
    simp [source,isotropic] at ht hs
    have h' := hs.resolve_right ha.ne'
    constructor <;> linarith
  · rintro ⟨ht,hs⟩
    rw [source, show 3*H^2-L = ρ by linarith, show L-2*K-3*H^2 = p by linarith]


end
end Theory.FlatExpansion
