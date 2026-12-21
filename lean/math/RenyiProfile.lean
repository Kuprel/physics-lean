import math.SymmetricMomentsRegion

/-!
# Exponential representation of paired Rényi overlaps

At index s the Rényi order is (1+s)/2. A profile stores the
geometric weights and half the log likelihood ratio. The sums
at indices +1 and -1 are the two normalizations.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical


def value {ι : Type*} (w x : ι → ℝ) [Fintype ι] (s : ℝ) :=
  ∑ i, w i * exp (s*x i)

structure Profile (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  score : ι → ℝ
  nn : ∀ i, 0 ≤ weight i
  plus : value weight score 1 = 1
  minus : value weight score (-1) = 1

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}

namespace Profile

variable (D : Profile ι)

def eval (s : ℝ) := value D.weight D.score s

def affinity := ∑ i, D.weight i

def geom (s : ℝ) := √(D.eval (-s)*D.eval s)

theorem witness : ∃ i, 0 < D.weight i := by
  by_contra! u
  have h : value D.weight D.score 1 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [le_antisymm (u i) (D.nn i),zero_mul]
  exact one_ne_zero (D.plus.symm.trans h)

theorem eval_pos (s : ℝ) : 0 < D.eval s := by
  obtain ⟨i,h⟩ := D.witness
  exact Finset.sum_pos' (fun j _ => mul_nonneg (D.nn j) (exp_pos _).le)
    ⟨i,Finset.mem_univ _,mul_pos h (exp_pos _)⟩

theorem affinity_pos : 0 < D.affinity := by
  obtain ⟨i,h⟩ := D.witness
  exact Finset.sum_pos' (fun j _ => D.nn j) ⟨i,Finset.mem_univ _,h⟩

theorem geom_pos (s : ℝ) : 0 < D.geom s :=
  sqrt_pos.mpr (mul_pos (D.eval_pos _) (D.eval_pos _))

theorem geom_one : D.geom 1 = 1 := by
  rw [geom,eval,eval,D.plus,D.minus,one_mul,sqrt_one]

theorem geom_zero : D.geom 0 = D.affinity := by
  have e : D.eval 0 = D.affinity := by simp [eval,value,affinity]
  rw [geom,neg_zero,e,← sq,sqrt_sq D.affinity_pos.le]

theorem geom_even (s : ℝ) : D.geom (-s) = D.geom s := by
  rw [geom,geom,neg_neg,mul_comm]

theorem sample [MeasurableSpace ι] [MeasurableSingletonClass ι] (s : ℝ) :
    Sample Measure.count D.weight D.score s (D.eval (-s)) (D.eval s) := by
  refine ⟨Integrable.of_finite,Integrable.of_finite,?_,?_⟩
  · simp only [integral_count,eval,value,neg_mul]
  rw [integral_count]
  rfl

theorem region (p : 0 < a) (q : a < b) :
    allowed a b (D.geom a/D.affinity) (D.geom b/D.affinity) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  exact forced (D.sample a) (D.sample b) p q (D.eval_pos _) (D.eval_pos _)
    (D.eval_pos _) (D.eval_pos _) Integrable.of_finite (ae_of_all _ D.nn) D.affinity_pos
    (integral_count _)

theorem affinity_le_one : D.affinity ≤ 1 := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have h := (D.sample 1).minimum_one one_pos (D.eval_pos _) (D.eval_pos _)
    Integrable.of_finite (ae_of_all _ D.nn)
  rw [integral_count,← geom,D.geom_one] at h
  exact h

end Profile

end
end Theory.RenyiRange
