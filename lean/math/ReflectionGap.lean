import Mathlib
import math.Irreducible

/-!
# From a positive form with decaying correlations to an operator with a gap

Start with a complex vector space of observables, a positive semidefinite
hermitian form and a linear step which is symmetric for the form. If the
correlation of each observable with its later copies stays bounded, the step
extends to a self-adjoint contraction S of the completed space. If the connected
correlations decay like qⁿ, with a prefactor that may depend on the observable,
then ‖S ψ‖ ≤ q ‖ψ‖ on the orthogonal complement of the vacuum, and the spectrum
of S lies in {1} together with the disc of radius q.

The prefactor disappears because ‖Sⁿψ‖⁴ ≤ ‖ψ‖² ‖S²ⁿψ‖². This is the argument
of `EuclideanDecay` in discrete time.
-/

set_option autoImplicit false

namespace Theory.ReflectionGap
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- A bounded sequence with f(n)² ≤ a f(2n) never exceeds a. -/
theorem doubling {a b : ℝ} (ha : 0 ≤ a) {f : ℕ → ℝ} (h : ∀ n, f n ^ 2 ≤ a * f (2*n))
    (hb : ∀ n, f n ≤ b) (n : ℕ) : f n ≤ a := by
  by_contra! bad
  have p : 0 < a := by
    refine ha.lt_of_ne fun e => ?_
    have v := h n
    rw [← e,zero_mul] at v
    have z : f n = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm v (sq_nonneg _))
    exact bad.ne (e ▸ z.symm)
  have grow (k : ℕ) : a + 2^k * (f n - a) ≤ f (2^k * n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have s : 2 * f (2^k * n) - a ≤ f (2 * (2^k * n)) := by
        apply le_of_mul_le_mul_left _ p
        linarith only [sq_nonneg (f (2^k * n) - a),h (2^k * n)]
      rw [show 2^(k+1) * n = 2 * (2^k * n) by ring,pow_succ']
      linarith only [ih,s]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((b - a) / (f n - a)) one_lt_two
  have g := (grow k).trans (hb _)
  linarith only [(div_lt_iff₀ (sub_pos.mpr bad)).mp hk,g]

/-- Complete a positive semidefinite form. Null vectors are identified with zero. -/
theorem realize {V : Type} [AddCommGroup V] [Module ℂ V] (c : PreInnerProductSpace.Core ℂ V) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (j : V →ₗ[ℂ] H), DenseRange j ∧ ∀ x y, ⟪j x,j y⟫_ℂ = c.inner x y := by
  let _ : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c
  exact ⟨UniformSpace.Completion V,inferInstance,inferInstance,inferInstance,
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := V)).toLinearMap,
    UniformSpace.Completion.denseRange_coe,fun x y => UniformSpace.Completion.inner_coe x y⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section
variable (S : H →L[ℂ] H) (sym : ∀ x y, ⟪S x,y⟫_ℂ = ⟪x,S y⟫_ℂ)
include sym

theorem power_symm (n : ℕ) (x y : H) : ⟪(S^n) x,y⟫_ℂ = ⟪x,(S^n) y⟫_ℂ := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,ih,sym,← mul_apply_eq_comp,← pow_succ',pow_succ]

theorem power_double (n : ℕ) (x : H) : ⟪(S^n) x,(S^n) x⟫_ℂ = ⟪x,(S^(2*n)) x⟫_ℂ := by
  rw [power_symm S sym,← mul_apply_eq_comp,← pow_add,two_mul]

/-- Decay of the correlations of one vector bounds a single step of the operator. -/
theorem step_bound {q C : ℝ} (hq : 0 ≤ q) (x : H)
    (h : ∀ n, ‖⟪x,(S^n) x⟫_ℂ‖ ≤ C * q^n) : ‖S x‖ ≤ q * ‖x‖ := by
  have e (n : ℕ) : ‖(S^n) x‖^2 = (⟪x,(S^(2*n)) x⟫_ℂ).re := by
    rw [← power_double S sym,inner_self_eq_norm_sq_to_K]
    norm_cast
  have b (n : ℕ) : ‖(S^n) x‖^2 ≤ C * q^(2*n) := (e n).trans_le ((Complex.re_le_norm _).trans (h _))
  rcases hq.eq_or_lt with z|p
  · have v := b 1
    rw [← z,pow_one,mul_one,zero_pow two_ne_zero,mul_zero] at v
    have w : ‖S x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm v (sq_nonneg _))
    rw [w,← z,zero_mul]
  let f (n : ℕ) := ‖(S^n) x‖^2 / q^(2*n)
  have k (n : ℕ) : f n ^ 2 ≤ ‖x‖^2 * f (2*n) := by
    have c : ‖(S^n) x‖^2 ≤ ‖x‖ * ‖(S^(2*n)) x‖ :=
      (e n).trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    have d : (‖(S^n) x‖^2)^2 ≤ ‖x‖^2 * ‖(S^(2*n)) x‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) c 2
    simp only [f]
    rw [div_pow,show (q^(2*n))^2 = q^(2*(2*n)) by ring,← mul_div_assoc]
    exact div_le_div_of_nonneg_right d (by positivity)
  have t := doubling (sq_nonneg ‖x‖) k (b := C)
    (fun n => (div_le_iff₀ (by positivity)).mpr (b n)) 1
  simp only [f,pow_one,mul_one] at t
  rw [div_le_iff₀ (by positivity),mul_comm,← mul_pow] at t
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp t

end

section
variable [CompleteSpace H] {j : V →ₗ[ℂ] H} (hj : DenseRange j) {T : V →ₗ[ℂ] V}
include hj

/-- The step on observables extends to a self-adjoint contraction. -/
theorem transfer (sym : ∀ x y, ⟪j (T x),j y⟫_ℂ = ⟪j x,j (T y)⟫_ℂ)
    (orbit : ∀ x, ∃ b : ℝ, ∀ n, ‖⟪j x,j ((T^n) x)⟫_ℂ‖ ≤ b) :
    ∃ S : H →L[ℂ] H, (∀ x, S (j x) = j (T x)) ∧ (∀ x y, ⟪S x,y⟫_ℂ = ⟪x,S y⟫_ℂ) ∧ ‖S‖ ≤ 1 := by
  have psym (n : ℕ) (x y : V) : ⟪j ((T^n) x),j y⟫_ℂ = ⟪j x,j ((T^n) y)⟫_ℂ := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ,mul_apply_eq_comp,ih,sym,← mul_apply_eq_comp,← pow_succ',pow_succ]
  have dbl (n : ℕ) (x : V) : ‖j ((T^n) x)‖^2 = (⟪j x,j ((T^(2*n)) x)⟫_ℂ).re := by
    have e : ⟪j ((T^n) x),j ((T^n) x)⟫_ℂ = ⟪j x,j ((T^(2*n)) x)⟫_ℂ := by
      rw [psym,← mul_apply_eq_comp,← pow_add,two_mul]
    rw [← e,inner_self_eq_norm_sq_to_K]
    norm_cast
  have bd (x : V) : ‖j (T x)‖ ≤ 1 * ‖j x‖ := by
    obtain ⟨b,hb⟩ := orbit x
    have k (n : ℕ) : (‖j ((T^n) x)‖^2)^2 ≤ ‖j x‖^2 * ‖j ((T^(2*n)) x)‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _)
        ((dbl n x).trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))) 2
    have t := doubling (f := fun n => ‖j ((T^n) x)‖^2) (sq_nonneg ‖j x‖) k
      (fun n => (dbl n x).trans_le ((Complex.re_le_norm _).trans (hb _))) 1
    rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp t
  let S : H →L[ℂ] H := (j ∘ₗ T).extendOfNorm j
  have e (x : V) : S (j x) = j (T x) := LinearMap.extendOfNorm_eq hj ⟨1,bd⟩ x
  refine ⟨S,e,fun x y => ?_,LinearMap.opNorm_extendOfNorm_le hj zero_le_one bd⟩
  refine hj.induction_on₂ (p := fun x y => ⟪S x,y⟫_ℂ = ⟪x,S y⟫_ℂ) ?_ (fun x y => ?_) x y
  · exact isClosed_eq ((S.continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner (S.continuous.comp continuous_snd))
  · rw [e,e,sym]

variable {S : H →L[ℂ] H} (e : ∀ x, S (j x) = j (T x)) (sym : ∀ x y, ⟪S x,y⟫_ℂ = ⟪x,S y⟫_ℂ)
  {w : V} (unit : ‖j w‖ = 1) (fix : T w = w) {q : ℝ} (hq : 0 ≤ q)
  (decay : ∀ x, ∃ C : ℝ, ∀ n, ‖⟪j x,j ((T^n) x)⟫_ℂ - ⟪j x,j w⟫_ℂ * ⟪j w,j x⟫_ℂ‖ ≤ C * q^n)
include e sym unit fix hq decay

omit [CompleteSpace H] in
/-- Away from the vacuum each step multiplies the norm by at most q. -/
theorem gap (ψ : H) (hψ : ⟪j w,ψ⟫_ℂ = 0) : ‖S ψ‖ ≤ q * ‖ψ‖ := by
  let P (ψ : H) := ψ - ⟪j w,ψ⟫_ℂ • j w
  have pc : Continuous P := by unfold P; fun_prop
  have fw : S (j w) = j w := by rw [e,fix]
  have fwn (n : ℕ) : (S^n) (j w) = j w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,mul_apply_eq_comp,fw,ih]
  have en (n : ℕ) (x : V) : (S^n) (j x) = j ((T^n) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ,mul_apply_eq_comp,e,ih,pow_succ,mul_apply_eq_comp]
  have ww : ⟪j w,j w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,unit]; norm_num
  have all (x : V) : ‖S (P (j x))‖ ≤ q * ‖P (j x)‖ := by
    obtain ⟨C,hC⟩ := decay x
    refine step_bound S sym hq _ fun n => (le_of_eq ?_).trans (hC n)
    congr 1
    have m : ⟪j w,(S^n) (j x)⟫_ℂ = ⟪j w,j x⟫_ℂ := by rw [← power_symm S sym,fwn]
    simp only [P,map_sub,map_smul,fwn,inner_sub_left,inner_sub_right,inner_smul_left,
      inner_smul_right,ww,en,inner_conj_symm]
    rw [← en,m]
    ring
  have c : ∀ ψ, ‖S (P ψ)‖ ≤ q * ‖P ψ‖ := fun ψ =>
    hj.induction_on (p := fun ψ => ‖S (P ψ)‖ ≤ q * ‖P ψ‖) ψ
      (isClosed_le (S.continuous.comp pc).norm (continuous_const.mul pc.norm)) all
  have z : P ψ = ψ := by simp only [P,hψ,zero_smul,sub_zero]
  have r := c ψ
  rwa [z] at r

/-- The value one belongs to the vacuum. Everything else lies in the disc of radius q. -/
theorem spectrum_gap : spectrum ℂ S ⊆ {1} ∪ Metric.closedBall 0 q := by
  have g := gap hj e sym unit fix hq decay
  have ww : ⟪j w,j w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,unit]; norm_num
  have fw : S (j w) = j w := by rw [e,fix]
  let E : H →L[ℂ] H := (innerSL ℂ (j w)).smulRight (j w)
  have ea (x : H) : E x = ⟪j w,x⟫_ℂ • j w := rfl
  have ee : E * E = E := by
    ext x
    simp only [mul_apply_eq_comp,ea,inner_smul_right,ww,mul_one]
  have se : S * E = E := by
    ext x
    simp only [mul_apply_eq_comp,ea,map_smul,fw]
  have es : E * S = E := by
    ext x
    simp only [mul_apply_eq_comp,ea,← sym,fw]
  let A := S - E
  have ae : A * E = 0 := by simp only [A,sub_mul,se,ee,sub_self]
  have an : ‖A‖ ≤ q := by
    refine A.opNorm_le_bound hq fun x => ?_
    have o : ⟪j w,x - E x⟫_ℂ = 0 := by rw [inner_sub_right,ea,inner_smul_right,ww,mul_one,sub_self]
    have a : A x = S (x - E x) := by
      change S x - E x = S (x - E x)
      rw [map_sub,← mul_apply_eq_comp,se]
    have b : ‖x - E x‖ ≤ ‖x‖ := by
      have p : ‖x‖^2 = ‖x - E x‖^2 + ‖E x‖^2 := by
        have o' : ⟪x - E x,j w⟫_ℂ = 0 := by rw [← inner_conj_symm,o,map_zero]
        have h : ⟪x - E x,E x⟫_ℂ = 0 :=
          (inner_smul_right _ _ _).trans (by rw [o',mul_zero])
        have t := norm_add_sq (𝕜 := ℂ) (x - E x) (E x)
        rw [h,sub_add_cancel,map_zero,mul_zero,add_zero] at t
        exact t
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      linarith only [p,sq_nonneg ‖E x‖]
    rw [a]
    exact (g _ o).trans (mul_le_mul_of_nonneg_left b hq)
  intro z hz
  by_contra! out
  simp only [Set.mem_union,Set.mem_singleton_iff,Metric.mem_closedBall,dist_zero_right,not_or,
    not_le] at out
  obtain ⟨z1,zq⟩ := out
  apply hz
  have ua : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A) := by
    by_contra na
    rcases subsingleton_or_nontrivial (H →L[ℂ] H) with s|s
    · exact na (isUnit_of_subsingleton _)
    exact absurd ((spectrum.norm_le_norm_of_mem (show z ∈ spectrum ℂ A from na)).trans an) zq.not_ge
  have ue : IsUnit (1 - (z:ℂ)⁻¹ • E) := by
    have z0 : z ≠ 0 := norm_pos_iff.mp (hq.trans_lt zq)
    have zs : z - 1 ≠ 0 := sub_ne_zero.mpr z1
    have k : z⁻¹ * (z-1)⁻¹ - (z-1)⁻¹ + z⁻¹ = 0 := by field_simp; ring
    have m1 : (1 - (z:ℂ)⁻¹ • E) * (1 + (z-1)⁻¹ • E) = 1 := by
      have t : (1 - (z:ℂ)⁻¹ • E) * (1 + (z-1)⁻¹ • E) =
          1 - (z⁻¹ * (z-1)⁻¹ - (z-1)⁻¹ + z⁻¹) • E := by
        simp only [sub_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,ee]
        module
      rw [t,k,zero_smul,sub_zero]
    have m2 : (1 + (z-1)⁻¹ • E) * (1 - (z:ℂ)⁻¹ • E) = 1 := by
      have t : (1 + (z-1)⁻¹ • E) * (1 - (z:ℂ)⁻¹ • E) =
          1 - (z⁻¹ * (z-1)⁻¹ - (z-1)⁻¹ + z⁻¹) • E := by
        simp only [mul_sub,add_mul,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,ee]
        module
      rw [t,k,zero_smul,sub_zero]
    exact ⟨⟨_,_,m1,m2⟩,rfl⟩
  have f : algebraMap ℂ (H →L[ℂ] H) z - S = (algebraMap ℂ (H →L[ℂ] H) z - A) * (1 - (z:ℂ)⁻¹ • E) := by
    have z0 : z ≠ 0 := norm_pos_iff.mp (hq.trans_lt zq)
    rw [mul_sub,mul_one,mul_smul_comm,sub_mul,ae,sub_zero,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul,smul_smul,inv_mul_cancel₀ z0,one_smul]
    simp only [A]
    abel
  change IsUnit (algebraMap ℂ (H →L[ℂ] H) z - S)
  rw [f]
  exact ua.mul ue

end

end
end Theory.ReflectionGap
