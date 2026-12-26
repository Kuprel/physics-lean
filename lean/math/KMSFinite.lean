import math.Thermal
import math.ModularStrip

/-!
# Finite KMS states

Use an orthonormal energy basis, with repetitions allowed. The modular
strip coordinate is z, so physical complex time in units ℏ = 1 is −iβz.
The state is an arbitrary trace-one matrix in this basis.
-/
namespace Theory.KMSFinite
open ModularStrip Matrix
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem regular_sum (f : ι → ℂ → ℂ) (h : ∀ i, Regular (f i)) :
    Regular (fun z => ∑ i, f i z) := by
  choose B hb using fun i => (h i).bound
  refine ⟨⟨DifferentiableOn.fun_sum fun i _ => (h i).hol.differentiableOn,
    continuousOn_finsetSum _ fun i _ => (h i).hol.continuousOn⟩, ∑ i, B i, fun z hz => ?_⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i z hz)

private theorem regular_term (a : ℂ) (w : ℝ) :
    Regular (fun z => a * Complex.exp (w * z)) := by
  have hd : Differentiable ℂ (fun z : ℂ => a * Complex.exp (w * z)) := by fun_prop
  refine ⟨hd.diffContOnCl, ‖a‖ * Real.exp |w|, fun z hz => ?_⟩
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hz.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hz.2)

variable [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ
variable (E : ι → ℝ) (β : ℝ) (ρ X Y : Mat ι)

def evolve (z : ℂ) (X : Mat ι) : Mat ι :=
  Matrix.of fun i j => Complex.exp (((E i - E j)*β : ℝ) * z) * X i j

omit [Fintype ι] [DecidableEq ι] in
theorem physical (z : ℂ) :
    evolve E β z X = Thermal.evolve E 1 (-(β : ℂ)*Complex.I*z) X := by
  ext i j
  simp only [evolve,Thermal.evolve,Matrix.of_apply,Complex.ofReal_one,div_one]
  congr 2
  push_cast
  linear_combination (E i - E j : ℂ) * β * z * Complex.I_sq

omit [Fintype ι] [DecidableEq ι] in
theorem start : evolve E β 0 X = X := by ext; simp [evolve]

def F (z : ℂ) := trace (ρ * evolve E β z X * Y)

omit [DecidableEq ι] in
theorem regular : Regular (F E β ρ X Y) := by
  have e : F E β ρ X Y = fun z => ∑ i, ∑ j, ((Y * ρ) i j * X j i) *
      Complex.exp (((E j - E i)*β : ℝ) * z) := by
    funext z
    rw [F,trace_mul_cycle]
    simp only [trace,diag_apply,Matrix.mul_apply,evolve,of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact regular_sum _ fun _ => regular_sum _ fun _ => regular_term _ _

def KMS : Prop := ∀ X Y : Mat ι,
  Boundary (fun t => F E β ρ X Y (edge t))
    (fun t => trace (ρ * Y * evolve E β (edge t) X))

omit [DecidableEq ι] in
theorem commute (h : KMS E β ρ) :
    ρ * evolve E β 1 X = X * ρ := by
  apply ext_iff_trace_mul_right.mpr
  intro A
  obtain ⟨U,hu,hl,hr⟩ := h X A
  have e := hu.unique (regular E β ρ X A) hl (right_mem 0)
  rw [hr] at e
  simp only [show edge 0 = 0 by simp [edge],add_zero,start,F] at e
  rw [← e,trace_mul_cycle]

variable [Nonempty ι]
def gibbs := Thermal.density E 1 β⁻¹

theorem gibbs_kms (hb : 0 < β) : KMS E β (gibbs E β) := by
  intro A B
  refine ⟨F E β (gibbs E β) A B,regular _ _ _ _ _,fun _ => rfl,fun t => ?_⟩
  have h := (Thermal.kms_boundary E (k := 1) (T := β⁻¹) (ℏ := 1) one_pos
    (inv_pos.mpr hb) one_pos (-(β : ℂ)*Complex.I*edge t) A B).2.2
  simp only [F,physical,gibbs]
  rw [show -(β : ℂ)*Complex.I*(1+edge t) =
    -(β : ℂ)*Complex.I*edge t - ((1 / (1*β⁻¹) : ℝ) : ℂ)*Complex.I by
      simp only [one_mul,one_div,inv_inv]; ring]
  exact h

omit [Fintype ι] [Nonempty ι] in
theorem single (i j : ι) :
    evolve E β 1 (Matrix.single i j 1) =
      Matrix.single i j (Complex.exp (((E i-E j)*β:ℝ) : ℂ)) := by
  ext a b
  by_cases hi : i = a
  · subst a
    by_cases hj : j = b
    · subst b
      simp [evolve]
    simp [evolve,Matrix.single_apply,hj]
  simp [evolve,Matrix.single_apply,hi]

omit [Nonempty ι] in
theorem diagonal_relation (h : KMS E β ρ) (i j : ι) :
    ρ i i * Complex.exp (((E i - E j)*β:ℝ) : ℂ) = ρ j j := by
  have k := commute E β ρ (Matrix.single i j 1) h
  rw [single] at k
  simpa using congrArg (fun A : Mat ι => A i j) k

/-- Normalization and the KMS boundary identity already force the full
matrix, including all coherences within degenerate energy spaces. -/
theorem iff_gibbs (hb : 0 < β) (ht : ρ.trace = 1) :
    KMS E β ρ ↔ ρ = gibbs E β := by
  refine ⟨fun h => ?_, fun he => he.symm ▸ gibbs_kms E β hb⟩
  have hg := gibbs_kms E β hb
  have tr : trace (gibbs E β) = 1 := (Thermal.density_state _ _ _).2
  ext i j
  by_cases hij : i = j
  · subst j
    have p (j : ι) : ρ i i * gibbs E β j j = gibbs E β i i * ρ j j := by
      rw [← diagonal_relation _ _ _ hg i j,← diagonal_relation _ _ _ h i j]
      ring
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => p j)
    simp only [← Finset.mul_sum] at e
    change ρ i i * trace (gibbs E β) = gibbs E β i i * trace ρ at e
    simpa [tr,ht] using e
  have e := commute E β ρ (Matrix.single j j 1) h
  rw [single] at e
  have z := congrArg (fun A : Mat ι => A i j) e
  simpa [hij,gibbs,Thermal.density,diagonal_apply] using z

end
end Theory.KMSFinite
