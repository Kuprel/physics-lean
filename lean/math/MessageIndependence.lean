import math.FinitePinsker
import math.Fano

/-!
# Distinguishing a message from an independent sample

Measure how far the joint law of a message and a readout is from
the product of its marginals. This controls every binary decision
made on the pair, including the event that the guess was correct.
There is no dependence on either alphabet size in the estimate.
-/
namespace Theory.Fano
noncomputable section
open Real ClassicalContinuity Shannon

variable {X Y : Type*} [Fintype X] [Fintype Y] {p : X → ℝ} {P : X → Y → ℝ}

def joint (p : X → ℝ) (P : X → Y → ℝ) (a : X × Y) := p a.1 * P a.1 a.2
def independent (p : X → ℝ) (P : X → Y → ℝ) (a : X × Y) :=
  p a.1 * output p P a.2

/-- The total variation distance from independent sampling. -/
def dependence (p : X → ℝ) (P : X → Y → ℝ) :=
  variation (joint p P) (independent p P)

theorem joint_total (tp : ∑ i, p i = 1) (t : ∀ i, ∑ y, P i y = 1) :
    ∑ a, joint p P a = 1 := by
  simp only [Fintype.sum_prod_type,joint,← Finset.mul_sum,t,mul_one,tp]

theorem independent_total (tp : ∑ i, p i = 1) (t : ∀ i, ∑ y, P i y = 1) :
    ∑ a, independent p P a = 1 := by
  simp only [Fintype.sum_prod_type,independent,← Finset.mul_sum,output_sum tp t,mul_one,tp]

omit [Fintype Y] in
theorem support (hp : ∀ i, 0 ≤ p i) (h : ∀ i y, 0 ≤ P i y)
    (i : X) (y : Y) (pos : 0 < p i * P i y) : 0 < output p P y :=
  pos.trans_le (Finset.single_le_sum (f := fun x => p x * P x y)
    (fun x _ => mul_nonneg (hp x) (h _ _)) (Finset.mem_univ i))

theorem information_eq (hp : ∀ i, 0 ≤ p i) (h : ∀ i y, 0 ≤ P i y) :
    information p P = ∑ a, joint p P a * (log (joint p P a) - log (independent p P a)) := by
  have eq (i : X) (y : Y) :
      joint p P (i,y) * (log (joint p P (i,y)) - log (independent p P (i,y))) =
      p i * (P i y * log (P i y)) - (p i * P i y) * log (output p P y) := by
    simp only [joint,independent]
    rcases (mul_nonneg (hp i) (h i y)).eq_or_lt with z|z
    · rw [← mul_assoc,← z,zero_mul,zero_mul,zero_mul,sub_zero]
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp z.ne'
    rw [log_mul a b,log_mul a (support hp h _ _ z).ne']
    ring
  rw [Fintype.sum_prod_type]
  simp only [eq,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i y => p i * P i y * log (output p P y))]
  simp only [← Finset.sum_mul,output,information,shannon,neg_mul,one_mul,mul_neg,
    Finset.sum_neg_distrib]
  ring

theorem independence_bound (hp : ∀ i, 0 ≤ p i) (tp : ∑ i, p i = 1)
    (h : ∀ i y, 0 ≤ P i y) (t : ∀ i, ∑ y, P i y = 1) :
    2 * dependence p P ^ 2 ≤ information p P := by
  rw [information_eq hp h]
  apply FinitePinsker.pinsker (p := joint p P) (q := independent p P)
    (fun a => mul_nonneg (hp a.1) (h a.1 a.2))
    (fun a => mul_nonneg (hp a.1) (output_nonneg hp h a.2))
    (joint_total tp t) (independent_total tp t)
  exact fun a pos => mul_pos (pos_of_mul_pos_left pos (h _ _)) (support hp h _ _ pos)

private theorem compare {Z : Type*} [Fintype Z] (f g u : Z → ℝ)
    (hu : ∀ z, u z ∈ Set.Icc (0:ℝ) 1) :
    (∑ z, f z * u z) - (∑ z, g z * u z) ≤ variation f g := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (hu z).1).trans
    (mul_le_of_le_one_right (le_max_right _ _) (hu z).2)

/-- Every bounded binary test, including a randomized decision. -/
theorem test_gap (tp : ∑ i, p i = 1) (t : ∀ i, ∑ y, P i y = 1)
    (u : X × Y → ℝ) (hu : ∀ z, u z ∈ Set.Icc (0:ℝ) 1) :
    |(∑ z, joint p P z * u z) - (∑ z, independent p P z * u z)| ≤ dependence p P := by
  rw [abs_sub_le_iff]
  refine ⟨compare _ _ _ hu,?_⟩
  exact (compare _ _ _ hu).trans_eq (variation_swap (joint_total tp t) (independent_total tp t))

theorem success_gap [DecidableEq X] (tp : ∑ i, p i = 1) (t : ∀ i, ∑ y, P i y = 1)
    (guess : Y → X) :
    |(1 - error p P guess) - ∑ y, p (guess y) * output p P y| ≤ dependence p P := by
  let u : X × Y → ℝ := fun z => if z.1 = guess z.2 then 1 else 0
  have eq (f : X × Y → ℝ) : ∑ z, f z * u z = ∑ y, f (guess y,y) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp [u]
  have joint_eq : (∑ y, joint p P (guess y,y)) = 1 - error p P guess := by
    apply eq_sub_of_add_eq
    rw [error,← Finset.sum_add_distrib,← output_sum tp t]
    exact Finset.sum_congr rfl fun y _ =>
      Finset.add_sum_erase _ (fun i => p i * P i y) (Finset.mem_univ (guess y))
  have bound := test_gap tp t u (by intro z; unfold u; split <;> simp)
  rw [eq,eq,joint_eq] at bound
  exact bound

theorem uniform_gap [DecidableEq X] (tp : ∑ i, uniform X i = 1)
    (t : ∀ i, ∑ y, P i y = 1) (guess : Y → X) :
    |(1 - error (uniform X) P guess) - 1 / (Fintype.card X : ℝ)| ≤
      dependence (uniform X) P := by
  have g := success_gap tp t guess
  have e : ∑ y, uniform X (guess y) * output (uniform X) P y =
      1 / (Fintype.card X : ℝ) := by
    change (∑ y, 1 / (Fintype.card X : ℝ) * output (uniform X) P y) = _
    rw [← Finset.mul_sum,output_sum tp t,mul_one]
  rwa [e] at g

end
end Theory.Fano
