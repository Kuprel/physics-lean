import Mathlib
import math.Irreducible

/-!
# Optimization of the two-spin CHSH functional

The sum and difference of Bob's settings are orthogonal. Their normalized
versions may be zero, so the upper bound also covers coincident or opposite
settings. The extremizers use two right singular vectors of the correlation map.
-/
namespace Theory.OptimalCHSH
noncomputable section
open NormedSpace
open scoped RealInnerProductSpace
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Corr := V →ₗ[ℝ] V
variable (T : Corr)

theorem dim : Module.finrank ℝ V = 3 := by simp [V]

def basis : OrthonormalBasis (Fin 3) ℝ V :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis dim

theorem spectral (i : Fin 3) :
    LinearMap.adjoint T (T (basis T i)) = (T.singularValues i.val ^ 2) • basis T i := by
  rw [LinearMap.sq_singularValues_fin T dim i]
  exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis dim i

theorem length (i : Fin 3) : ‖T (basis T i)‖ = T.singularValues i.val := by
  apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right,spectral,
    real_inner_smul_right,real_inner_self_eq_norm_sq,(basis T).orthonormal.1 i]
  ring

theorem spectral_sum (x : V) : ‖T x‖ ^ 2 =
    ∑ i : Fin 3, T.singularValues i.val ^ 2 * ⟪x, basis T i⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_left,
    ← (basis T).sum_inner_mul_inner (LinearMap.adjoint T (T x)) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.adjoint_inner_left,← LinearMap.adjoint_inner_right T x (T (basis T i)),
    spectral,real_inner_smul_right,real_inner_comm x (basis T i)]
  ring

theorem unit_estimate (x : V) (hx : ‖x‖ ≤ 1) :
    ‖T x‖ ^ 2 ≤ T.singularValues 1 ^ 2 +
      (T.singularValues 0 ^ 2 - T.singularValues 1 ^ 2) * ⟪x, basis T 0⟫ ^ 2 := by
  have ex : ∑ i : Fin 3, ⟪x,basis T i⟫ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (basis T).sum_inner_mul_inner x x]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x (basis T i),sq]
  have h21 : T.singularValues 2 ^ 2 ≤ T.singularValues 1 ^ 2 :=
    pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone (by decide)) 2
  rw [spectral_sum]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ] at ex ⊢
  norm_num at ex ⊢
  have hsum := ex.le.trans (show ‖x‖^2 ≤ 1 by nlinarith [norm_nonneg x])
  linarith only [mul_le_mul_of_nonneg_left hsum (sq_nonneg (T.singularValues 1)),
    mul_le_mul_of_nonneg_right h21 (sq_nonneg ⟪x,basis T 2⟫)]

theorem two_components (x y z : V) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ⟪x,y⟫ = 0) (hz : ‖z‖ = 1) : ⟪x,z⟫ ^ 2 + ⟪y,z⟫ ^ 2 ≤ 1 := by
  have e := sq_nonneg ‖z - (⟪x,z⟫ • x + ⟪y,z⟫ • y)‖
  rw [norm_sub_sq_real,hz,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm x z,real_inner_comm y z,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,hxy,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs] at e
  have x1 : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
  have y1 : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
  linarith only [e,mul_le_mul_of_nonneg_left x1 (sq_nonneg ⟪x,z⟫),
    mul_le_mul_of_nonneg_left y1 (sq_nonneg ⟪y,z⟫)]

theorem pair_estimate (x y : V) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ⟪x,y⟫ = 0) :
    ‖T x‖ ^ 2 + ‖T y‖ ^ 2 ≤ T.singularValues 0 ^ 2 + T.singularValues 1 ^ 2 := by
  have h01 : T.singularValues 1 ^ 2 ≤ T.singularValues 0 ^ 2 :=
    pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone (by decide)) 2
  have h := two_components x y (basis T 0) hx hy hxy ((basis T).orthonormal.1 0)
  linarith only [unit_estimate T x hx,unit_estimate T y hy,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h01)]

def score (a c b d : V) : ℝ := ⟪a,T (b+d)⟫ + ⟪c,T (b-d)⟫
def radius := √(T.singularValues 0 ^ 2 + T.singularValues 1 ^ 2)

theorem normalized_bound (x : V) : ‖NormedSpace.normalize x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (norm_normalize h).le

theorem normalized_length (x : V) :
    ‖T x‖ = ‖x‖ * ‖T (NormedSpace.normalize x)‖ := by
  have e := congrArg (fun z => ‖T z‖) (norm_smul_normalize x)
  simpa only [map_smul,norm_smul,Real.norm_eq_abs,abs_norm] using e.symm

theorem upper (a c b d : V) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    |score T a c b d| ≤ 2 * radius T := by
  let x := NormedSpace.normalize (b+d)
  let y := NormedSpace.normalize (b-d)
  have ort : ⟪x,y⟫ = 0 := by
    have e : ⟪b+d,b-d⟫ = 0 := by
      rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq,real_inner_comm b d,hb,hd]
      ring
    simp only [x,y,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right,e,mul_zero]
  have len : ‖b+d‖^2 + ‖b-d‖^2 = 4 := by
    rw [norm_add_sq_real,norm_sub_sq_real,hb,hd]; ring
  have bd := pair_estimate T x y (normalized_bound _) (normalized_bound _) ort
  have hr : radius T ^ 2 = T.singularValues 0 ^ 2 + T.singularValues 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc
    _ ≤ |⟪a,T (b+d)⟫| + |⟪c,T (b-d)⟫| := abs_add_le _ _
    _ ≤ ‖a‖ * ‖T (b+d)‖ + ‖c‖ * ‖T (b-d)‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = ‖b+d‖ * ‖T x‖ + ‖b-d‖ * ‖T y‖ := by
      rw [ha,hc,one_mul,one_mul,normalized_length T (b+d),normalized_length T (b-d)]
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by unfold radius; positivity)
      calc
        _ ≤ (‖b+d‖^2 + ‖b-d‖^2) * (‖T x‖^2 + ‖T y‖^2) := by
          linarith only [sq_nonneg (‖b+d‖ * ‖T y‖ - ‖b-d‖ * ‖T x‖)]
        _ ≤ _ := by rw [len,mul_pow,hr]; linarith

include T in
theorem aligned (z : V) : ∃ a : V, ‖a‖ = 1 ∧ ⟪a,z⟫ = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨basis T 0,(basis T).orthonormal.1 _,by simp [h]⟩
  refine ⟨NormedSpace.normalize z,norm_normalize h,?_⟩
  rw [NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]

theorem attained :
    ∃ a c b d : V, ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ score T a c b d = 2 * radius T := by
  let x := basis T 0
  let y := basis T 1
  have hx := (basis T).orthonormal.1 (0 : Fin 3)
  have hy := (basis T).orthonormal.1 (1 : Fin 3)
  have ort : ⟪x,y⟫ = 0 := (basis T).orthonormal.2 (show (0 : Fin 3) ≠ 1 by decide)
  by_cases hz : radius T = 0
  · refine ⟨x,x,x,x,hx,hx,hx,hx,?_⟩
    have h := upper T x x x x hx hx hx hx
    simpa [hz] using h
  obtain ⟨a,ha,ea⟩ := aligned T (T x)
  obtain ⟨c,hc,ec⟩ := aligned T (T y)
  have ex : ⟪a,T x⟫ = T.singularValues 0 := ea.trans (length T 0)
  have ey : ⟪c,T y⟫ = T.singularValues 1 := ec.trans (length T 1)
  let u := T.singularValues 0 • x
  let v := T.singularValues 1 • y
  have eu : ‖u‖ = T.singularValues 0 := by
    simp only [u,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (T.singularValues_nonneg _),show ‖x‖ = 1 from hx,mul_one]
  have ev : ‖v‖ = T.singularValues 1 := by
    simp only [v,norm_smul,Real.norm_eq_abs,abs_of_nonneg (T.singularValues_nonneg _),
      show ‖y‖ = 1 from hy,mul_one]
  have e : ⟪u,v⟫ = 0 := by simp [u,v,real_inner_smul_left,real_inner_smul_right,ort]
  have hr : 0 ≤ radius T := Real.sqrt_nonneg _
  have hr2 : radius T ^ 2 = T.singularValues 0 ^ 2 + T.singularValues 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hb : ‖u+v‖ = radius T := (sq_eq_sq₀ (norm_nonneg _) hr).mp (by
    rw [norm_add_sq_real,eu,ev,e,hr2]; ring)
  have hd : ‖u-v‖ = radius T := (sq_eq_sq₀ (norm_nonneg _) hr).mp (by
    rw [norm_sub_sq_real,eu,ev,e,hr2]; ring)
  refine ⟨a,c,(radius T)⁻¹ • (u+v),(radius T)⁻¹ • (u-v),ha,hc,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg hr,hb,inv_mul_cancel₀ hz]
  · rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg hr,hd,inv_mul_cancel₀ hz]
  · rw [score,← smul_add,← smul_sub,show u+v+(u-v) = (2:ℝ) • u by module,
      show u+v-(u-v) = (2:ℝ) • v by module]
    simp only [u,v,map_smul,real_inner_smul_right,ex,ey]
    field_simp
    linarith only [hr2]

end
end Theory.OptimalCHSH
