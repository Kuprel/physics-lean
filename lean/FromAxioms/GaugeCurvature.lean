import FromAxioms.CoupledAction

/-!
# The nonlinear term in the gauge field strength

At one point let A,B be the connection components and D their curl.
The generator c and its first derivatives p,q vary independently.
Commuting the mixed partials gives the variation of the curl used below.
The correction to D is allowed to be any bilinear function of A,B.
-/
namespace FromAxioms.GaugeCurvature
open Matrix CoupledAction
noncomputable section

variable {S : Type*} [Ring S] [Algebra ℂ S]

def comm (A B : S) := A*B - B*A

def variation (F : S →ₗ[ℂ] S →ₗ[ℂ] S) (D A B c p q : S) :=
  comm D c + comm B p - comm A q + F (p + comm A c) B + F A (q + comm B c)

def covariant (F : S →ₗ[ℂ] S →ₗ[ℂ] S) :=
  ∀ D A B c p q, variation F D A B c p q = comm (D + F A B) c

theorem unique (F : S →ₗ[ℂ] S →ₗ[ℂ] S) :
    covariant F ↔ ∀ A B, F A B = comm A B := by
  constructor
  · intro h A B
    have e := h 0 0 B 0 A 0
    simp [variation,comm] at e
    exact (eq_neg_of_add_eq_zero_right e).trans (neg_sub _ _)
  · intro h D A B c p q
    simp only [variation,h,comm]
    noncomm_ring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℂ R]
    (T : ι → R) (f : ι → ι → ι → ℂ) (ind : LinearIndependent ℂ T)
    (closure : ∀ a b, T a * T b - T b * T a = ∑ c, f a b c • T c)
    (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)

include ind closure in
/-- In the adjoint representation the very same structure constants
determined by the charges fix the quadratic correction to the curl. -/
theorem components (h : covariant F) (a b : ι) :
    F (adj f a) (adj f b) = ∑ c, f a b c • adj f c :=
  ((unique F).mp h _ _).trans (adjoint_closure T f ind closure a b)

/-- Invariance of the trace pairing for arbitrary contracted components. -/
theorem kinetic (h : covariant F) (D A B E X Y c p q u v : Matrix ι ι ℂ) :
    (variation F D A B c p q * (E + F X Y) +
      (D + F A B) * variation F E X Y c u v).trace = 0 := by
  rw [h,h]
  generalize D + F A B = M
  generalize E + F X Y = N
  rw [show comm M c * N + M * comm N c = M*N*c - c*(M*N) by
    unfold comm
    noncomm_ring, trace_sub,trace_mul_comm,sub_self]

include ind closure in
/-- The pure quartic term is fixed by f and the quadratic form. -/
theorem quartic (h : covariant F) (a b c d : ι) :
    (F (adj f a) (adj f b) * F (adj f c) (adj f d)).trace =
      ∑ i, ∑ j, f a b i * (f c d j * quadratic f i j) := by
  rw [components T f ind closure F h,components T f ind closure F h]
  rw [Finset.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul,trace_smul,Finset.mul_sum,trace_sum,Finset.smul_sum]
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul,quadratic]

end
end FromAxioms.GaugeCurvature
