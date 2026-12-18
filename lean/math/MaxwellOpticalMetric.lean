import math.HyperbolicChart

/-!
# The optical metric and the energy norm for Maxwell fluxes

Take a nonsingular spatial frame Z for the positive constitutive matrix
G = ZᵀZ. For metric dt² − h the relation is G = h/√det h. Thus
h = G/det G and its inverse is det G times G⁻¹.
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff

abbrev Mat := Matrix Index Index ℝ
abbrev Six := Index ⊕ Index

def gram (Z : Mat) := Zᵀ * Z
def metric (Z : Mat) := Z.det⁻¹ ^ 2 • gram Z
def dual (Z W : Mat) := Z.det^2 • (W * Wᵀ)
def length (x : Space) := √(x ⬝ᵥ x)
def speed (Z W : Mat) (ξ : Space) := |Z.det| * length (ξ ᵥ* W)

theorem squared_nonneg (x : Space) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem length_nonneg (x : Space) : 0 ≤ length x := sqrt_nonneg _

@[simp] theorem length_sq (x : Space) : length x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (squared_nonneg x)

theorem length_scale (r : ℝ) (x : Space) : length (r • x) = |r| * length x := by
  unfold length
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem speed_scale (Z W : Mat) {r : ℝ} (hr : 0 ≤ r) (ξ : Space) :
    speed Z W (r • ξ) = r * speed Z W ξ := by
  rw [speed,speed,smul_vecMul,length_scale,abs_of_nonneg hr,mul_left_comm]

theorem gram_pair (Z : Mat) (x y : Space) :
    x ⬝ᵥ gram Z *ᵥ y = (Z *ᵥ x) ⬝ᵥ (Z *ᵥ y) := by
  rw [gram,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

theorem speed_sq (Z W : Mat) (ξ : Space) :
    speed Z W ξ ^ 2 = ξ ⬝ᵥ dual Z W *ᵥ ξ := by
  rw [speed,mul_pow,sq_abs,length_sq,dual,smul_mulVec,dotProduct_smul,
    ← mulVec_mulVec,dotProduct_mulVec,mulVec_transpose,smul_eq_mul]

variable {Z W : Mat}

theorem nonsingular (h : Z * W = 1) : Z.det ≠ 0 := by
  have k := congrArg det h
  rw [det_mul,det_one] at k
  exact left_ne_zero_of_mul_eq_one k

theorem inverse_metric (h : Z * W = 1) : metric Z * dual Z W = 1 := by
  have e : W * Z = 1 := mul_eq_one_comm.mp h
  rw [metric,dual,gram,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc,
    ← Matrix.mul_assoc Z,h,one_mul,← transpose_mul,e,transpose_one,
    smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (nonsingular h)),one_smul]

theorem metric_det (h : Z * W = 1) : (metric Z).det = (Z.det⁻¹ ^ 2)^2 := by
  rw [metric,det_smul,gram,det_mul,det_transpose,Fintype.card_fin]
  have hz := nonsingular h
  field_simp

theorem volume (h : Z * W = 1) : √(metric Z).det = Z.det⁻¹ ^ 2 := by
  rw [metric_det h,Real.sqrt_sq (sq_nonneg _)]

theorem positive (h : Z * W = 1) {x : Space} (hx : x ≠ 0) :
    0 < x ⬝ᵥ metric Z *ᵥ x := by
  have hz := nonsingular h
  have p : Z *ᵥ x ≠ 0 := by
    intro e
    have g := congrArg (fun y => W *ᵥ y) e
    simp only [mulVec_mulVec,mul_eq_one_comm.mp h,one_mulVec,mulVec_zero] at g
    exact hx g
  rw [metric,smul_mulVec,dotProduct_smul,gram_pair,smul_eq_mul]
  exact mul_pos (by positivity)
    ((squared_nonneg _).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp p)))

theorem dot_bound (u v : Space) :
    |u ⬝ᵥ v| ≤ length u * length v := by
  have k := squared_nonneg (u ⨯₃ v)
  rw [cross_dot_cross,dotProduct_comm v u] at k
  have p := length_nonneg u
  have q := length_nonneg v
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,length_sq,length_sq]
  nlinarith

theorem cross_bound (u v : Space) : length (u ⨯₃ v) ≤ length u * length v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (length_nonneg _) (length_nonneg _))
  rw [mul_pow,length_sq,length_sq,length_sq,cross_dot_cross,dotProduct_comm v u]
  exact sub_le_self _ (mul_self_nonneg _)

theorem poynting (x y k : Space) :
    |2 * (x ⬝ᵥ k ⨯₃ y)| ≤ length k * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  rw [triple_product_permutation,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have m := (dot_bound k (y ⨯₃ x)).trans
    (mul_le_mul_of_nonneg_left (cross_bound y x) (length_nonneg _))
  refine (mul_le_mul_of_nonneg_left m zero_le_two).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (length_nonneg _)
  nlinarith [sq_nonneg (length y - length x),length_sq x,length_sq y]

theorem triple_frame (x y z : Space) (Z : Mat) :
    (x ᵥ* Z) ⬝ᵥ (y ᵥ* Z) ⨯₃ (z ᵥ* Z) = (x ⬝ᵥ y ⨯₃ z) * Z.det := by
  rw [triple_product_eq_det,triple_product_eq_det]
  refine Eq.trans ?_ (det_mul (of ![x,y,z]) Z)
  apply congrArg det
  ext i j
  fin_cases i <;> rfl

theorem symbol_bound (h : Z * W = 1) (x y ξ : Space) :
    |2 * ((x ᵥ* Z) ⬝ᵥ ξ ⨯₃ (y ᵥ* Z))| ≤
      speed Z W ξ * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have e := triple_frame x (ξ ᵥ* W) y Z
  rw [vecMul_vecMul,mul_eq_one_comm.mp h,vecMul_one] at e
  rw [e,← mul_assoc,abs_mul,speed,mul_comm _ |Z.det|,mul_assoc]
  exact mul_le_mul_of_nonneg_left (poynting ..) (abs_nonneg _)

end
end Theory.CurvedMaxwell
