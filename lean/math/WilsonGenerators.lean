import math.WilsonFrobenius

/-!
# Generators with a scalar Casimir sum, and the second derivative of a plaquette

`Generators R K C` consists of one-parameter subgroups θ_k of the gauge group with velocities X_k
in the representation ρ. The matrices X_k are skew, ∑ X_k* X_k = C, and the numbers Re tr(X_k* M)
obey Bessel's inequality. For SU(n) the off-diagonal directions have C = n - 1.

Let two opposite links of a plaquette move along such a subgroup with the speeds a and b. The
plaquette is a product A B, where only B moves: B(t) = θ(-tb) B θ(ta). `pair_deriv` is the
derivative of its trace, and `bend_le` bounds the sum of the second derivatives over k by
C N (3(a-b)² + 24 b² (1 - tr A) + 4 a² (1 - tr AB)), with normalized traces.
-/

set_option autoImplicit false

namespace Theory.WilsonGenerators
open Filter Topology Theory.WilsonTransfer Theory.WilsonFrobenius
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]

/-- One-parameter subgroups whose velocities have a scalar Casimir sum. -/
structure Generators (R : Colour G N) (K : Type) [Fintype K] (C : ℝ) where
  flow : K → ℝ → G
  add : ∀ k s t, flow k (s + t) = flow k s * flow k t
  X : K → Matrix N N ℂ
  skew : ∀ k, (X k)ᴴ = -X k
  deriv : ∀ k, HasDerivAt (fun t => R.ρ (flow k t)) (X k) 0
  casimir : ∑ k, (X k)ᴴ * X k = C • (1 : Matrix N N ℂ)
  bessel : ∀ M : Matrix N N ℂ, ∑ k, ⟪X k,M⟫_ℝ^2 ≤ ‖M‖^2

/-- The two sides of a link which moves with the speeds a and b. -/
def bracket (a b : ℝ) (X M : Matrix N N ℂ) : Matrix N N ℂ :=
  a • (X * M) - b • (M * X)

omit [DecidableEq N] in
theorem bracket_cont {Y : Type} [TopologicalSpace Y] {f : Y → Matrix N N ℂ} (h : Continuous f)
    (a b : ℝ) (X : Matrix N N ℂ) : Continuous fun y => bracket a b X (f y) := by
  unfold bracket
  fun_prop

omit [DecidableEq N] in
theorem trace_cont {Y : Type} [TopologicalSpace Y] {f : Y → Matrix N N ℂ} (h : Continuous f) :
    Continuous fun y => (f y).trace.re := Complex.continuous_re.comp h.matrix_trace

theorem bracket_trace (a b : ℝ) (X M W : Matrix N N ℂ) :
    (M * (a • (W * X) - b • (X * W))).trace = (bracket a b X M * W).trace := by
  have e : (M * (W * X)).trace = (X * M * W).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc]
  simp only [bracket,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.trace_sub,Matrix.trace_smul,
    e,Matrix.mul_assoc]

namespace Generators
variable {R : Colour G N} {K : Type} [Fintype K] {C : ℝ} (g : Generators R K C)

theorem zero (k : K) : g.flow k 0 = 1 := by
  have h := g.add k 0 0
  rw [add_zero] at h
  exact left_eq_mul.mp h

theorem neg (k : K) (t : ℝ) : g.flow k (-t) = (g.flow k t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← g.add,neg_add_cancel,g.zero]

theorem scaled (k : K) (a : ℝ) : HasDerivAt (fun t => R.ρ (g.flow k (t * a))) (a • g.X k) 0 := by
  have h := g.deriv k
  rw [show (0:ℝ) = 0 * a by ring] at h
  exact h.scomp (0:ℝ) (hasDerivAt_mul_const a)

/-- The derivative of a trace when one factor moves on both sides. -/
theorem pair_deriv (k : K) (a b : ℝ) (M : Matrix N N ℂ) (w : G) :
    HasDerivAt (fun t => (M * R.ρ (g.flow k (t * -b) * w * g.flow k (t * a))).trace.re)
      (bracket a b (g.X k) M * R.ρ w).trace.re 0 := by
  have p := ((g.scaled k (-b)).mul_const (R.ρ w)).mul (g.scaled k a)
  have q := p.const_mul M
  let L : Matrix N N ℂ →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ (Matrix.traceLinearMap N ℝ ℂ)
  have r := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) q
  refine (r.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · change _ = (M * (R.ρ (g.flow k (t * -b)) * R.ρ w * R.ρ (g.flow k (t * a)))).trace.re
    rw [map_mul,map_mul]
  change (M * _).trace.re = _
  rw [← bracket_trace]
  congr 3
  simp only [zero_mul,g.zero,map_one,one_mul,mul_one,neg_smul,neg_mul,smul_mul_assoc,
    mul_smul_comm]
  abel

theorem sum_left (M : Matrix N N ℂ) : ∑ k, ‖g.X k * M‖^2 = C * ‖M‖^2 := by
  have e (k : K) : ‖g.X k * M‖^2 = (Mᴴ * ((g.X k)ᴴ * g.X k) * M).trace.re := by
    rw [← real_inner_self_eq_norm_sq,inner_def,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [e]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,← Finset.mul_sum,g.casimir,
    mul_smul_comm,mul_one,smul_mul_assoc,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    ← inner_def,real_inner_self_eq_norm_sq]

theorem casimir_right : ∑ k, g.X k * (g.X k)ᴴ = C • (1 : Matrix N N ℂ) := by
  rw [← g.casimir]
  exact Finset.sum_congr rfl fun k _ => by rw [g.skew,neg_mul,mul_neg]

theorem sum_right (M : Matrix N N ℂ) : ∑ k, ‖M * g.X k‖^2 = C * ‖M‖^2 := by
  have e (k : K) : ‖M * g.X k‖^2 = (Mᴴ * M * (g.X k * (g.X k)ᴴ)).trace.re := by
    rw [← real_inner_self_eq_norm_sq,inner_def,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [e]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,g.casimir_right,mul_smul_comm,mul_one,
    Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,← inner_def,
    real_inner_self_eq_norm_sq]

include g in
theorem casimir_nonneg [Nonempty N] : 0 ≤ C := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := g.sum_left (R.ρ 1)
  rw [norm_sq] at h
  refine nonneg_of_mul_nonneg_left ?_ n0
  rw [← h]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

omit [TopologicalSpace G] in
theorem square_add (A B : Matrix N N ℂ) : ‖A + B‖^2 ≤ 2 * ‖A‖^2 + 2 * ‖B‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
  nlinarith only [h,sq_nonneg (‖A‖ - ‖B‖)]

omit [TopologicalSpace G] in
theorem square_sub (A B : Matrix N N ℂ) : ‖A - B‖^2 ≤ 2 * ‖A‖^2 + 2 * ‖B‖^2 := by
  have h := square_add A (-B)
  rwa [norm_neg,← sub_eq_add_neg] at h

theorem commute_sub (X U : Matrix N N ℂ) :
    ‖X * U - U * X‖^2 ≤ 2 * ‖X * (U - 1)‖^2 + 2 * ‖(U - 1) * X‖^2 := by
  have e : X * U - U * X = X * (U - 1) - (U - 1) * X := by noncomm_ring
  rw [e]
  exact square_sub _ _

/-- The second derivative for one direction. -/
theorem bracket_le (k : K) (a b : ℝ) (A B : G) :
    -(bracket a b (g.X k) (bracket a b (g.X k) (R.ρ A)) * R.ρ B).trace.re ≤
      3/2 * ‖bracket a b (g.X k) (R.ρ A)‖^2 +
        a^2 * (‖g.X k * (R.ρ (A * B) - 1)‖^2 + ‖(R.ρ (A * B) - 1) * g.X k‖^2) := by
  set X := g.X k with hX
  set u := R.ρ A with hu
  set E := bracket a b X u with hE
  set U := R.ρ (A * B) with hU
  have uu : uᴴ * u = 1 := star_mul_self R A
  have vv : u * uᴴ = 1 := mul_star_self R A
  have UB : u * R.ρ B = U := by rw [hu,hU,map_mul]
  have wU : R.ρ B = uᴴ * U := by rw [← UB,← Matrix.mul_assoc,uu,Matrix.one_mul]
  have sX : Xᴴ = -X := g.skew k
  let D := E * uᴴ
  have nD : ‖D‖ = ‖E‖ := norm_star R A E
  have ED : E = D * u := by rw [Matrix.mul_assoc,uu,Matrix.mul_one]
  have eD : D = a • X - b • (u * X * uᴴ) := by
    simp only [D,hE,bracket,sub_mul,smul_mul_assoc,Matrix.mul_assoc,vv,Matrix.mul_one]
  have sD : Dᴴ = -D := by
    rw [eD]
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,sX,star_trivial,neg_mul,mul_neg,smul_neg,Matrix.mul_assoc]
    abel
  have bX : b • (u * X) = a • (X * u) - E := by
    rw [hE,bracket]
    abel
  -- the second derivative in terms of D
  have key : bracket a b X E * R.ρ B = D * (D * U) + a • (D * (U * X - X * U)) +
      a • (X * (D * U) - D * (U * X)) := by
    have t : b • (E * X) = a • (D * (X * u)) - D * E := by
      rw [ED,Matrix.mul_assoc,← mul_smul_comm,bX,mul_sub,mul_smul_comm,← ED]
    rw [bracket,t,wU]
    have p : X * E * (uᴴ * U) = X * (D * U) := by
      simp only [D,Matrix.mul_assoc]
    have q : D * (X * u) * (uᴴ * U) = D * (X * U) := by
      have : u * (uᴴ * U) = U := by rw [← Matrix.mul_assoc,vv,Matrix.one_mul]
      simp only [Matrix.mul_assoc,this]
    have r : D * E * (uᴴ * U) = D * (D * U) := by
      simp only [D,Matrix.mul_assoc]
    rw [sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,p,q,r,mul_sub,smul_sub,smul_sub]
    abel
  have cyc : (X * (D * U) - D * (U * X)).trace = 0 := by
    rw [Matrix.trace_sub,Matrix.trace_mul_comm X,Matrix.mul_assoc,sub_self]
  have tr : -(bracket a b X E * R.ρ B).trace.re = ⟪D,D * U⟫_ℝ + a * ⟪D,U * X - X * U⟫_ℝ := by
    rw [key,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,cyc,smul_zero,
      add_zero,inner_def,inner_def,sD,neg_mul,neg_mul,Matrix.trace_neg,Matrix.trace_neg,
      Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,Complex.neg_re,Complex.neg_re]
    ring
  have s1 : ⟪D,D * U⟫_ℝ ≤ ‖D‖^2 := by
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [hU,norm_right,sq]
  have s2 : a * ⟪D,U * X - X * U⟫_ℝ ≤ 1/2 * ‖D‖^2 + 1/2 * (a^2 * ‖X * U - U * X‖^2) := by
    have i := real_inner_le_norm D (a • (U * X - X * U))
    rw [inner_smul_right,norm_smul,norm_sub_rev,Real.norm_eq_abs] at i
    have j := sq_nonneg (‖D‖ - |a| * ‖X * U - U * X‖)
    have l : (|a| * ‖X * U - U * X‖)^2 = a^2 * ‖X * U - U * X‖^2 := by rw [mul_pow,sq_abs]
    nlinarith only [i,j,l]
  have s3 := mul_le_mul_of_nonneg_left (commute_sub X U) (sq_nonneg a)
  rw [tr]
  rw [nD] at s1 s2
  linarith only [s1,s2,s3]

/-- The square of a turned matrix, summed over the directions. -/
theorem bracket_sum [Nonempty N] (a b : ℝ) (A : G) : ∑ k, ‖bracket a b (g.X k) (R.ρ A)‖^2 ≤
    C * Fintype.card N * (2 * (a - b)^2 + 16 * b^2 * (1 - R.trace A)) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have d : ‖R.ρ A - 1‖^2 = 2 * Fintype.card N * (1 - R.trace A) := by
    have c := cost_norm R A 1
    rw [inv_one,mul_one,map_one] at c
    rw [c]
    field_simp
  have e (k : K) : ‖bracket a b (g.X k) (R.ρ A)‖^2 ≤ 2 * (a - b)^2 * ‖g.X k * R.ρ A‖^2 +
      4 * b^2 * (‖g.X k * (R.ρ A - 1)‖^2 + ‖(R.ρ A - 1) * g.X k‖^2) := by
    have s : bracket a b (g.X k) (R.ρ A) =
        (a - b) • (g.X k * R.ρ A) + b • (g.X k * R.ρ A - R.ρ A * g.X k) := by
      rw [bracket,sub_smul,smul_sub]
      abel
    have h := square_add ((a - b) • (g.X k * R.ρ A)) (b • (g.X k * R.ρ A - R.ρ A * g.X k))
    rw [← s,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,
      sq_abs] at h
    have c := mul_le_mul_of_nonneg_left (commute_sub (g.X k) (R.ρ A)) (sq_nonneg b)
    linarith only [h,c]
  refine (Finset.sum_le_sum fun k _ => e k).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,g.sum_left,
    g.sum_left,g.sum_right,norm_sq,d]
  ring

/-- **The second derivative of a plaquette**, summed over the directions. -/
theorem bend_le [Nonempty N] (a b : ℝ) (A B : G) :
    -∑ k, (bracket a b (g.X k) (bracket a b (g.X k) (R.ρ A)) * R.ρ B).trace.re ≤
      C * Fintype.card N * (3 * (a - b)^2 + 24 * b^2 * (1 - R.trace A) +
        4 * a^2 * (1 - R.trace (A * B))) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have d : ‖R.ρ (A * B) - 1‖^2 = 2 * Fintype.card N * (1 - R.trace (A * B)) := by
    have c := cost_norm R (A * B) 1
    rw [inv_one,mul_one,map_one] at c
    rw [c]
    field_simp
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum fun k _ => g.bracket_le k a b A B).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,g.sum_left,
    g.sum_right,d]
  linarith only [g.bracket_sum a b A]

/-- When only one of the two links moves, the second derivative is a trace. -/
theorem bend_single [Nonempty N] {a b : ℝ} (h : a = 0 ∨ b = 0) (A B : G) :
    -∑ k, (bracket a b (g.X k) (bracket a b (g.X k) (R.ρ A)) * R.ρ B).trace.re ≤
      C * Fintype.card N * (a - b)^2 := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have c0 := g.casimir_nonneg
  have t : (R.ρ A * R.ρ B).trace.re ≤ Fintype.card N := by
    have b := (abs_le.mp (R.bound (A * B))).2
    rwa [Colour.trace,div_le_one n0,map_mul] at b
  have main : -∑ k, (bracket a b (g.X k) (bracket a b (g.X k) (R.ρ A)) * R.ρ B).trace.re =
      C * (a - b)^2 * (R.ρ A * R.ρ B).trace.re := by
    rcases h with rfl | rfl
    · have e (k : K) : -(bracket 0 b (g.X k) (bracket 0 b (g.X k) (R.ρ A)) * R.ρ B).trace.re =
          b^2 * ((g.X k)ᴴ * g.X k * (R.ρ B * R.ρ A)).trace.re := by
        have r : (R.ρ A * g.X k * g.X k * R.ρ B).trace =
            (g.X k * g.X k * (R.ρ B * R.ρ A)).trace := by
          rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        have z (M : Matrix N N ℂ) : bracket 0 b (g.X k) M = (-b) • (M * g.X k) := by
          rw [bracket,zero_smul,zero_sub,neg_smul]
        rw [z,z,g.skew]
        simp only [smul_mul_assoc,smul_smul,neg_mul,Matrix.trace_smul,Matrix.trace_neg,
          Complex.real_smul,Complex.re_ofReal_mul,Complex.neg_re,r]
        ring
      rw [← Finset.sum_neg_distrib,Finset.sum_congr rfl fun k _ => e k,← Finset.mul_sum,
        ← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,g.casimir,smul_mul_assoc,
        Matrix.one_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
        Matrix.trace_mul_comm]
      ring
    have e (k : K) : -(bracket a 0 (g.X k) (bracket a 0 (g.X k) (R.ρ A)) * R.ρ B).trace.re =
        a^2 * ((g.X k)ᴴ * g.X k * (R.ρ A * R.ρ B)).trace.re := by
      have z (M : Matrix N N ℂ) : bracket a 0 (g.X k) M = a • (g.X k * M) := by
        rw [bracket,zero_smul,sub_zero]
      rw [z,z,g.skew]
      simp only [smul_mul_assoc,mul_smul_comm,smul_smul,neg_mul,Matrix.trace_smul,
        Matrix.trace_neg,Complex.real_smul,Complex.re_ofReal_mul,Complex.neg_re,Matrix.mul_assoc]
      ring
    rw [← Finset.sum_neg_distrib,Finset.sum_congr rfl fun k _ => e k,← Finset.mul_sum,
      ← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,g.casimir,smul_mul_assoc,
      Matrix.one_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    ring
  rw [main]
  exact (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq (by ring)

end Generators
end
end Theory.WilsonGenerators
