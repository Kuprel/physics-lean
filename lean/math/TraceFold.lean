import math.TraceStrip
import math.TracePower

/-!
# The difference of an element and its mirror image

Let ι and κ be two maps of a C*-algebra B into A which have the same trace, such that κ(b)*ι(b) has a positive
trace. In the applications B consists of the functions on one side of a plane, and κ(b) is the mirror image.
Then the norm of ι(b) - κ(b) in L^p is at most 2 - 1/p times the norm of ι(b), instead of the trivial
factor 2.
-/

set_option autoImplicit false

namespace Theory.TraceFold
open Complex NormedSpace Filter Topology Complex.HadamardThreeLines
open Theory.TraceNorm Theory.TraceState Theory.TraceStrip Theory.TracePower
noncomputable section

variable {A : Type*} [CStarAlgebra A]

section
variable {B : Type*} [CStarAlgebra B]

/-- The trace of the image of an element. -/
def pull (s : State A) (ι : B →⋆ₐ[ℂ] A) : State B where
  map := s.map.comp ((ι : B →ₗ[ℂ] A).mkContinuous 1 fun b => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le ι b)
  comm a b := by
    change s.map (ι (a * b)) = s.map (ι (b * a))
    rw [map_mul ι,map_mul ι,s.comm]
  map_star a := by
    change s.map (ι (star a)) = _
    rw [map_star,s.map_star]
    rfl
  pos a := by
    change 0 ≤ (s.map (ι (star a * a))).re
    rw [map_mul,map_star]
    exact s.pos _
  one := by
    change s.map (ι 1) = 1
    rw [map_one,s.one]

theorem pull_map (s : State A) (ι : B →⋆ₐ[ℂ] A) (b : B) : (pull s ι).map b = s.map (ι b) := rfl

/-- The image of b has the same norms as b. -/
theorem norm_pull (s : State A) (ι : B →⋆ₐ[ℂ] A) (n : ℕ) (b : B) :
    s.trace.norm n (ι b) = (pull s ι).trace.norm n b := by
  induction n generalizing b with
  | zero =>
    simp only [Trace.norm]
    rw [← map_star,← map_mul,s.trace_map,State.trace_map,pull_map]
  | succ n ih =>
    simp only [Trace.norm]
    rw [← map_star,← map_mul,ih]

theorem norm_isometry_le {u : B} (h : star u * u = 1) : ‖u‖ ≤ 1 := by
  have a := CStarRing.norm_star_mul_self (x := u)
  have b := CStarRing.norm_star_mul_self (x := (1:B))
  rw [h] at a
  rw [star_one,one_mul] at b
  nlinarith only [a,b,norm_nonneg u,norm_nonneg (1:B),sq_nonneg (‖(1:B)‖ - 1),sq_nonneg (‖u‖ - 1)]

/-- The analytic family b R^(-1/2+Pz/2) with R = b*b + ε. Its value at z = 1/P is b. -/
def family (b : B) (ε : ℝ) (P : ℕ) (z : ℂ) : B := b * power (base b ε) (-(1/2) + P * z / 2)

theorem family_diff (b : B) (ε : ℝ) (P : ℕ) : Differentiable ℂ (family b ε P) := by
  have h : Differentiable ℂ fun z : ℂ => -(1/2) + (P:ℂ) * z / 2 := by fun_prop
  exact ((power_diff (base b ε)).comp h).const_mul b

theorem family_value (b : B) (ε : ℝ) {P : ℕ} (hP : P ≠ 0) : family b ε P (1 / P) = b := by
  have h : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP
  have e : -(1/2) + (P:ℂ) * (1 / P) / 2 = 0 := by
    rw [mul_one_div_cancel h]
    ring
  rw [family,e,power_zero,mul_one]

theorem family_bound (b : B) (ε : ℝ) (P : ℕ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖family b ε P z‖ ≤ ‖b‖ * Real.exp ((1/2 + P/2) * ‖CFC.log (base b ε)‖) := by
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((power_norm _ _).trans ?_) (norm_nonneg _))
  obtain ⟨h0,h1⟩ : 0 ≤ z.re ∧ z.re ≤ 1 := hz
  have e : (-(1/2) + (P:ℂ) * z / 2).re = -(1/2) + P * z.re / 2 := by simp
  have p : (0:ℝ) ≤ P := Nat.cast_nonneg P
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [e,abs_le]
  constructor <;> nlinarith only [h0,h1,p,mul_nonneg p h0,mul_le_mul_of_nonneg_left h1 p]

theorem family_left (b : B) {ε : ℝ} (hε : 0 < ε) (P : ℕ) (y : ℝ) : ‖family b ε P (y * I)‖ ≤ 1 := by
  have r : ((P:ℂ) * (y * I) / 2).re = 0 := by simp
  rw [family,power_add,← mul_assoc]
  refine (norm_mul_le _ _).trans ?_
  exact mul_le_one₀ (half_norm hε) (norm_nonneg _) (norm_isometry_le (power_unitary _ r))

theorem family_right (s : State B) (b : B) {ε : ℝ} (hε : 0 < ε) {P : ℕ} (hP : 1 ≤ P) (y : ℝ) :
    s.trace.norm 0 (family b ε P (1 + y * I)) ^ 2 ≤ (s.map (base b ε ^ P)).re := by
  have r : ((P:ℂ) * (y * I) / 2).re = 0 := by simp
  have e : -(1/2) + (P:ℂ) * (1 + y * I) / 2 = ((P:ℂ) - 1)/2 + (P:ℂ) * (y * I) / 2 := by ring
  have u := power_unitary (base b ε) r
  rw [power_star,power_comm,← power_star] at u
  rw [family,e,power_add,← mul_assoc,s.trace.norm_right u]
  exact edge_norm s hε hP

/-- The mean square of a difference with a positive correlation. -/
theorem sub_sq_le (s : State A) (x y : A) (h : 0 ≤ (s.map (star y * x)).re) :
    s.trace.norm 0 (x - y) ^ 2 ≤ s.trace.norm 0 x ^ 2 + s.trace.norm 0 y ^ 2 := by
  have e : star (x - y) * (x - y) = star x * x + star y * y - star x * y - star y * x := by
    rw [star_sub]
    noncomm_ring
  rw [← s.trace_map] at h
  rw [s.trace.norm_zero_sq,s.trace.norm_zero_sq,s.trace.norm_zero_sq,e,map_sub,map_sub,map_add,
    s.trace.swap x y]
  linarith only [h,s.trace.swap x y]

/-- The bound for ε > 0. -/
theorem fold_eps (s : State A) (ι κ : B →⋆ₐ[ℂ] A)
    (same : ∀ b, s.map (κ b) = s.map (ι b)) (pos : ∀ b, 0 ≤ (s.map (star (κ b) * ι b)).re) (n : ℕ) (b : B)
    {ε : ℝ} (hε : 0 < ε) : s.trace.norm n (ι b - κ b) ≤
      2 ^ (1 - 1/2^n : ℝ) * √(2 * ((pull s ι).map (base b ε ^ 2^n)).re) ^ (1/2^n : ℝ) := by
  have cont (φ : B →⋆ₐ[ℂ] A) (x : B) : ‖φ x‖ ≤ ‖x‖ := NonUnitalStarAlgHom.norm_apply_le φ x
  have diff (φ : B →⋆ₐ[ℂ] A) : Differentiable ℂ fun z => φ (family b ε (2^n) z) :=
    ((φ : B →ₗ[ℂ] A).mkContinuous 1 fun x => by
      rw [one_mul]
      exact cont φ x).differentiable.comp (family_diff b ε (2^n))
  have P0 : (2:ℕ)^n ≠ 0 := pow_ne_zero _ two_ne_zero
  have two (φ : B →⋆ₐ[ℂ] A) (h : ∀ b, s.map (φ b) = s.map (ι b)) (x : B) :
      s.trace.norm 0 (φ x) = (pull s ι).trace.norm 0 x := by
    simp only [Trace.norm]
    rw [← map_star,← map_mul,s.trace_map,State.trace_map,pull_map,h]
  have key := strip s (H := fun z => ι (family b ε (2^n) z) - κ (family b ε (2^n) z))
    ((diff ι).sub (diff κ)).diffContOnCl
    (K := 2 * (‖b‖ * Real.exp ((1/2 + ((2^n : ℕ) : ℝ)/2) * ‖CFC.log (base b ε)‖)))
    (fun z hz => by
      have q := family_bound b ε (2^n) hz
      linarith only [q,norm_sub_le (ι (family b ε (2^n) z)) (κ (family b ε (2^n) z)),
        cont ι (family b ε (2^n) z),cont κ (family b ε (2^n) z)])
    (M₀ := 2) (M₁ := √(2 * ((pull s ι).map (base b ε ^ 2^n)).re))
    (fun y => by
      have q := family_left b hε (2^n) y
      linarith only [q,norm_sub_le (ι (family b ε (2^n) (y * I))) (κ (family b ε (2^n) (y * I))),
        cont ι (family b ε (2^n) (y * I)),cont κ (family b ε (2^n) (y * I))])
    (fun y => by
      refine Real.le_sqrt_of_sq_le ((sub_sq_le s _ _ (pos _)).trans ?_)
      rw [two ι (fun _ => rfl),two κ same]
      have q := family_right (pull s ι) b hε (Nat.one_le_two_pow (n := n)) y
      linarith only [q]) n
  have v : family b ε (2^n) ((1/2^n : ℝ) : ℂ) = b := by
    have e : ((1/2^n : ℝ) : ℂ) = 1 / ((2^n : ℕ) : ℂ) := by push_cast; rfl
    rw [e,family_value b ε P0]
  simp only [v] at key
  exact key
end

/-- **The difference of two copies.** Let ι and κ have the same trace, and let κ(b)*ι(b) always have a trace
with a nonnegative real part. Then the norm of ι(b) - κ(b) of exponent p = 2^(n+1) is at most 2 - 1/p times
the norm of ι(b). -/
theorem fold (s : State A) {B : Type*} [CStarAlgebra B] (ι κ : B →⋆ₐ[ℂ] A)
    (same : ∀ b, s.map (κ b) = s.map (ι b)) (pos : ∀ b, 0 ≤ (s.map (star (κ b) * ι b)).re) (n : ℕ) (b : B) :
    s.trace.norm n (ι b - κ b) ≤ (2 - 1/2^(n+1)) * s.trace.norm n (ι b) := by
  set N := s.trace.norm n (ι b) with hN
  have N0 : 0 ≤ N := s.trace.norm_nonneg n _
  have P0 : (0:ℝ) < 2^n := by positivity
  -- the limit ε → 0
  have cont : Continuous fun x : ℝ => (2:ℝ) ^ (1 - 1/2^n : ℝ) * √(2 * x) ^ (1/2^n : ℝ) := by
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity))
  have lim := (cont.tendsto _).comp (base_limit (pull s ι) b (2^n))
  have key := ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => fold_eps s ι κ same pos n b hε)
  have value : ((pull s ι).map ((star b * b)^2^n)).re = (N^2^n)^2 := by
    rw [← State.trace_map,← Trace.norm_pow,← norm_pull,← hN,← pow_mul,← pow_succ]
  rw [value] at key
  have root : √(2 * (N^2^n)^2) ^ (1/2^n : ℝ) = 2 ^ (1/2^(n+1) : ℝ) * N := by
    rw [Real.sqrt_mul zero_le_two,Real.sqrt_sq (pow_nonneg N0 _),
      Real.mul_rpow (Real.sqrt_nonneg _) (pow_nonneg N0 _),Real.sqrt_eq_rpow,← Real.rpow_mul zero_le_two]
    congr 1
    · congr 1
      rw [pow_succ]
      field_simp
    · have e : (1/2^n : ℝ) = ((2^n : ℕ) : ℝ)⁻¹ := by push_cast; exact one_div _
      rw [e]
      exact Real.pow_rpow_inv_natCast N0 (pow_ne_zero _ two_ne_zero)
  have e : (1 - 1/2^n : ℝ) + 1/2^(n+1) = 1 - 1/2^(n+1) := by
    rw [pow_succ]
    field_simp
    ring
  rw [root,← mul_assoc,← Real.rpow_add two_pos,e] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ N0)
  -- Bernoulli's inequality for the exponent 1 - 1/p
  have t0 : (0:ℝ) ≤ 1/2^(n+1) := by positivity
  have t1 : (1:ℝ)/2^(n+1) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have q := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num)
    (sub_nonneg.mpr t1) (sub_le_self 1 t0)
  rw [one_add_one_eq_two] at q
  linarith only [q]

/-- **The difference of an element and its mirror image.** If a belongs to one side of the mirror, then the
norm of a - θ(a) of exponent p = 2^(n+1) is at most 2 - 1/p times the norm of a. -/
theorem _root_.Theory.TraceState.Mirror.fold {s : State A} (m : Mirror s) (n : ℕ) {a : A} (h : a ∈ m.half) :
    s.trace.norm n (a - m.θ a) ≤ (2 - 1/2^(n+1)) * s.trace.norm n a := by
  let _ : CStarAlgebra m.half := StarSubalgebra.cstarAlgebra m.half (h_closed := m.closed)
  exact Theory.TraceFold.fold s m.half.subtype (m.θ.comp m.half.subtype) (fun b => m.θ_map b)
    (fun b => m.pos b b.2) n ⟨a,h⟩

end
end Theory.TraceFold
