import math.RenyiWindow

/-!
# Positive probability pairs and the Petz spectral weights

The coefficient W can consist of ones, or of the squared overlaps
between eigenbases. Zero coefficients are allowed.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}
variable {W P Q : ι → ℝ} {α : ℝ}

structure Pair (W P Q : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ W i
  left : ∀ i, 0 < P i
  right : ∀ i, 0 < Q i
  ptotal : ∑ i, W i*P i = 1
  qtotal : ∑ i, W i*Q i = 1

def directed (W P Q : ι → ℝ) (α : ℝ) := ∑ i, W i*(P i ^ α * Q i ^ (1-α))
def paired (W P Q : ι → ℝ) (α : ℝ) := √(directed W Q P α * directed W P Q α)
def affinity (W P Q : ι → ℝ) := ∑ i, W i*√(P i * Q i)
def divergence (W P Q : ι → ℝ) (α : ℝ) :=
  (log (directed W P Q α)/(α-1) + log (directed W Q P α)/(α-1))/2

def mid (W P Q : ι → ℝ) := fun i => W i * exp ((log (P i) + log (Q i))/2)
def diff (P Q : ι → ℝ) := fun i => (log (P i) - log (Q i))/2

namespace Pair

variable (h : Pair W P Q)
include h

theorem eval_eq (s : ℝ) :
    value (mid W P Q) (diff P Q) s = directed W P Q ((1+s)/2) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mid,diff,mul_assoc,← exp_add,Real.rpow_def_of_pos (h.left _),
    Real.rpow_def_of_pos (h.right _),← exp_add]
  congr 2
  ring

theorem coeff (i : ι) : mid W P Q i = W i*√(P i * Q i) := by
  rw [mid,← log_mul (h.left i).ne' (h.right i).ne',sqrt_eq_rpow,
    Real.rpow_def_of_pos (mul_pos (h.left _) (h.right _)),div_eq_mul_one_div]

omit h in
def profile (h : Pair W P Q) : Profile ι where
  weight := mid W P Q
  score := diff P Q
  nn i := mul_nonneg (h.nn i) (exp_pos _).le
  plus := by
    rw [h.eval_eq,show (1+1)/2 = (1:ℝ) by norm_num,directed]
    simpa only [sub_self,Real.rpow_zero,Real.rpow_one,mul_one] using
      h.ptotal
  minus := by
    rw [h.eval_eq,show (1+-1)/2 = (0:ℝ) by norm_num,directed]
    simpa only [sub_zero,Real.rpow_zero,Real.rpow_one,one_mul] using
      h.qtotal

theorem affinity_eq : h.profile.affinity = affinity W P Q :=
  Finset.sum_congr rfl fun i _ => h.coeff i

theorem forward (α : ℝ) : h.profile.eval (2*α-1) = directed W P Q α := by
  change value (mid W P Q) (diff P Q) (2*α-1) = _
  rw [h.eval_eq,show (1+(2*α-1))/2 = α by ring]

theorem reverse (α : ℝ) : h.profile.eval (-(2*α-1)) = directed W Q P α := by
  rw [show -(2*α-1) = 2*(1-α)-1 by ring,h.forward,directed,directed,sub_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (P i ^ (1-α))]

theorem geom_eq (α : ℝ) : h.profile.geom |2*α-1| = paired W P Q α := by
  have k : h.profile.geom |2*α-1| = h.profile.geom (2*α-1) := by
    rcases le_total 0 (2*α-1) with p|p
    · rw [abs_of_nonneg p]
    rw [abs_of_nonpos p,h.profile.geom_even]
  rw [k,Profile.geom,h.forward,h.reverse,paired]

theorem necessary (p : 0 < |2*α-1|) (q : |2*α-1| ≠ 1) :
    window |2*α-1| (affinity W P Q) (paired W P Q α) := by
  rw [← h.affinity_eq,← h.geom_eq]
  exact h.profile.necessary p q

theorem directed_pos (α : ℝ) : 0 < directed W P Q α :=
  (h.profile.eval_pos _).trans_eq (h.forward α)

theorem divergence_eq (α : ℝ) :
    divergence W P Q α = log (paired W P Q α) / (α-1) := by
  have p := h.directed_pos α
  have q := (h.profile.eval_pos _).trans_eq (h.reverse α)
  rw [divergence,paired,Real.log_sqrt (mul_pos q p).le,log_mul q.ne' p.ne']
  ring

end Pair

end
end Theory.RenyiRange
