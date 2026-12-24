import math.TraceNorm

/-!
# Traces on C*-algebras, shifts and reflections

`State A` is a continuous positive normalised trace on a unital C*-algebra A. The main example is the
expectation of the normalised trace on the continuous matrix functions of a compact configuration space.
`State.trace` is the trace of `Theory.TraceNorm`, so we have the norms of all levels.

`Mirror s` is a shift σ along an axis and a reflection θ of this axis, together with the closed
*-algebra `half` of the functions on one side of the mirror. `Mirror.pos` is reflection positivity.
`walk` is the sum of the translates of f, where the translate by t is carried back along the axis with u
on the left and with v on the right.
-/

set_option autoImplicit false

namespace Theory.TraceState
open Theory.TraceNorm
open scoped ComplexConjugate
noncomputable section

/-- A continuous positive normalised trace on a C*-algebra. -/
structure State (A : Type*) [CStarAlgebra A] where
  map : A →L[ℂ] ℂ
  comm : ∀ a b, map (a * b) = map (b * a)
  map_star : ∀ a, map (star a) = conj (map a)
  pos : ∀ a, 0 ≤ (map (star a * a)).re
  one : map 1 = 1

namespace State
variable {A : Type*} [CStarAlgebra A] (s : State A)

/-- The real part, as a trace on the real algebra. -/
def trace : Trace A where
  map := Complex.reLm.comp (s.map.toLinearMap.restrictScalars ℝ)
  comm a b := congrArg Complex.re (s.comm a b)
  map_star a := by
    change (s.map (star a)).re = (s.map a).re
    rw [s.map_star,Complex.conj_re]
  pos a := s.pos a
  one := by
    change (s.map 1).re = 1
    rw [s.one,Complex.one_re]

theorem trace_map (a : A) : s.trace.map a = (s.map a).re := rfl

theorem sq_im (a : A) : (s.map (star a * a)).im = 0 := by
  have h := s.map_star (star a * a)
  rw [star_mul,star_star] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem map_sq (a : A) : s.map (star a * a) = ((s.trace.norm 0 a ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,s.trace.norm_zero_sq,s.trace_map]
  · rw [Complex.ofReal_im,s.sq_im]

/-- The Cauchy-Schwarz inequality for the complex trace. -/
theorem norm_map_le (a b : A) : ‖s.map (star a * b)‖ ≤ s.trace.norm 0 a * s.trace.norm 0 b := by
  set z := s.map (star a * b) with hz
  by_cases h : z = 0
  · rw [h,_root_.norm_zero]
    exact mul_nonneg (s.trace.norm_nonneg _ _) (s.trace.norm_nonneg _ _)
  -- turn a such that the value is real
  let w : ℂ := z / ‖z‖
  have n0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  have w1 : conj w * w = 1 := by
    have e : conj z * z = (‖z‖ : ℂ)^2 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    simp only [w,map_div₀,Complex.conj_ofReal]
    rw [div_mul_div_comm,e,pow_two,div_self (mul_ne_zero n0 n0)]
  have wz : conj w * z = (‖z‖ : ℂ) := by
    have e : conj z * z = (‖z‖ : ℂ)^2 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    simp only [w,map_div₀,Complex.conj_ofReal]
    rw [div_mul_eq_mul_div,e,pow_two,mul_div_assoc,div_self n0,mul_one]
  have e1 : star (w • a) * b = conj w • (star a * b) := by
    rw [star_smul,smul_mul_assoc,Complex.star_def]
  have e2 : s.trace.norm 0 (w • a) = s.trace.norm 0 a := by
    simp only [Trace.norm]
    rw [star_smul,smul_mul_smul_comm,Complex.star_def,w1,one_smul]
  have k := s.trace.map_le (w • a) b
  rw [e2,s.trace_map,e1,_root_.map_smul,smul_eq_mul,← hz,wz,Complex.ofReal_re] at k
  exact k

theorem isometry_contracts {u : A} (h : star u * u = 1) : s.trace.Contracts u := Trace.Contracts.isometry h

/-- An element of norm at most 1 is a contraction. -/
theorem contracts {c : A} (h : ‖c‖ ≤ 1) : s.trace.Contracts c := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have k : 0 ≤ 1 - star c * c := by
    rw [sub_nonneg]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg c)).mp ?_
    rw [CStarRing.norm_star_mul_self]
    nlinarith only [h,norm_nonneg c]
  obtain ⟨d,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp k
  intro a
  have e : star a * a = star (c * a) * (c * a) + star (d * a) * (d * a) := by
    have f : star (d * a) * (d * a) = star a * (1 - star c * c) * a := by
      rw [star_mul,hd]
      noncomm_ring
    rw [f,star_mul]
    noncomm_ring
  have p := s.trace.pos (d * a)
  have q := congrArg s.trace.map e
  rw [map_add] at q
  linarith only [p,q]

/-- Multiplication by a bounded element. -/
theorem norm_mul_le (n : ℕ) (c a : A) : s.trace.norm n (c * a) ≤ ‖c‖ * s.trace.norm n a := by
  by_cases h : c = 0
  · simp [h]
  have n0 : 0 < ‖c‖ := norm_pos_iff.mpr h
  have k : s.trace.Contracts ((‖c‖⁻¹ : ℝ) • c) := s.contracts (by
    rw [_root_.norm_smul,norm_inv,_root_.norm_norm,inv_mul_cancel₀ n0.ne'])
  have q := k.left n a
  rw [smul_mul_assoc,s.trace.norm_smul,abs_of_pos (inv_pos.mpr n0)] at q
  rwa [inv_mul_le_iff₀ n0] at q

theorem norm_mul_le_right (n : ℕ) (a c : A) : s.trace.norm n (a * c) ≤ s.trace.norm n a * ‖c‖ := by
  have k := s.norm_mul_le n (star c) (star a)
  rw [← star_mul,s.trace.norm_star,s.trace.norm_star,_root_.norm_star] at k
  exact k.trans_eq (mul_comm _ _)

theorem norm_le_norm (n : ℕ) (a : A) : s.trace.norm n a ≤ ‖a‖ := by
  simpa using s.norm_mul_le n a 1

end State

/-! ## Shifts and reflections -/

/-- A shift σ along an axis, a reflection θ of this axis, and the functions on one side. The operator
`σ ∘ θ` is the reflection which exchanges the two ends of the first step. -/
structure Mirror {A : Type*} [CStarAlgebra A] (s : State A) where
  σ : A →⋆ₐ[ℂ] A
  θ : A →⋆ₐ[ℂ] A
  half : StarSubalgebra ℂ A
  closed : IsClosed (half : Set A)
  σ_map : ∀ a, s.map (σ a) = s.map a
  θ_map : ∀ a, s.map (θ a) = s.map a
  θθ : ∀ a, θ (θ a) = a
  σθ : ∀ a, σ (θ (σ (θ a))) = a
  up : ∀ a ∈ half, σ a ∈ half
  pos : ∀ a ∈ half, 0 ≤ (s.map (star (θ a) * a)).re

/-- A unitary element u of the first step which the reflection of the step maps to its inverse, and an
element h which is mapped to -u*hu. -/
structure Mirror.Odd {A : Type*} [CStarAlgebra A] {s : State A} (m : Mirror s) (u h : A) : Prop where
  hu : u ∈ m.half
  uu : star u * u = 1
  uu' : u * star u = 1
  ru : m.σ (m.θ u) = star u
  hh : h ∈ m.half
  rh : m.σ (m.θ h) = -(star u * h * u)

section
variable {A : Type*} [CStarAlgebra A]

/-- The sum of the translates of f by 0,1,…,T-1, carried back with u and v. -/
def walk (σ : A →⋆ₐ[ℂ] A) (u v f : A) : ℕ → A
  | 0 => 0
  | T+1 => f + u * σ (walk σ u v f T) * star v

theorem norm_star_hom (s : State A) {σ : A →⋆ₐ[ℂ] A} (h : ∀ a, s.map (σ a) = s.map a) (n : ℕ) (a : A) :
    s.trace.norm n (σ a) = s.trace.norm n a := by
  induction n generalizing a with
  | zero =>
    simp only [Trace.norm]
    rw [← map_star,← map_mul,s.trace_map,s.trace_map,h]
  | succ n ih =>
    simp only [Trace.norm]
    rw [← map_star,← map_mul,ih]

end

end
end Theory.TraceState
