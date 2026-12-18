import math.WilsonHolonomy
import math.WilsonPatchLoss

/-!
# Exponential bounds for overlapping local detectors under a positive density

A uniform one-patch density comparison survives multiplication by
bounded positive detectors with bounded overlap. Sequential tilting
therefore gives a Laplace bound even for dependent detectors.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G J : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {D : C(I → G,ℝ)} {K a q : ℝ} {A : Set I}


variable (μ : Measure (I → G)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem LocalCost.expectation (h : LocalCost D A K) (p : ∀ x, 0 < D x)
    {F : C(I → G,ℝ)} (f : ∀ x, 0 ≤ F x) (z : 0 ≤ q)
    (e : prior μ A F = q • (1 : C(I → G,ℝ))) :
    exp (-K) * q * (∫ x, D x ∂μ) ≤ ∫ x, F x * D x ∂μ := by
  obtain ⟨E,l,y,u⟩ := h.majorant p
  have m : (∫ x, F x * E x ∂μ) = q * ∫ x, E x ∂μ := by
    change (∫ x, (F * E) x ∂μ) = _
    rw [← prior_integral μ A,prior_product μ A l,e,smul_mul_assoc,one_mul]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_mono (int_cont μ D) (int_cont μ E) y) z) (exp_pos _).le).trans
  rw [← m,← integral_const_mul]
  apply integral_mono ((int_cont μ (F*E)).const_mul _) (int_cont μ (F*D))
  intro x
  change exp (-K) * (F x * E x) ≤ F x * D x
  rw [mul_left_comm,exp_neg,inv_mul_eq_div]
  apply mul_le_mul_of_nonneg_left _ (f x)
  exact (div_le_iff₀' (exp_pos _)).mpr (u x)


variable {F : J → C(I → G,ℝ)} {s : Finset J}

def tilted (F : J → C(I → G,ℝ)) (s : Finset J) (D : C(I → G,ℝ)) :=
  (∏ i ∈ s, F i) * D

omit [Fintype I] [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem tilt_positive (p : ∀ x, 0 < D x) (l : ∀ i x, exp (-a) ≤ F i x) (s : Finset J)
    (x : I → G) : 0 < tilted F s D x := by
  rw [tilted,ContinuousMap.mul_apply,ContinuousMap.prod_apply]
  exact mul_pos (Finset.prod_pos fun i _ => (exp_pos _).trans_le (l i x)) (p x)

omit [Fintype I] [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem tilt_cost {m : ℕ} (h : LocalCost D A K) (p : ∀ x, 0 < D x)
    (l : ∀ i x, exp (-a) ≤ F i x) (u : ∀ i x, F i x ≤ 1) (z : 0 ≤ a)
    (t : Finset J) (d : t.card ≤ m)
    (r : ∀ i ∈ s, i ∉ t → Uses Aᶜ (F i)) :
    LocalCost (tilted F s D) A (K + m*a) := by
  intro x y e
  have g : (∏ i ∈ s, F i x) ≤ ∏ i ∈ s, (if i ∈ t then exp a else 1) * F i y := by
    apply Finset.prod_le_prod (fun i _ => (exp_pos _).le.trans (l i x))
    intro i j
    by_cases b : i ∈ t
    · rw [if_pos b]
      apply (u i x).trans
      have v := l i y
      rw [exp_neg] at v
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mp v
    rw [if_neg b,one_mul,r i j b _ _ e]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,← exp_nat_mul] at g
  have k : (s.filter (· ∈ t)).card ≤ m :=
    (Finset.card_le_card (show s.filter (· ∈ t) ⊆ t from fun _ b => (Finset.mem_filter.mp b).2)).trans d
  have m' := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k : (_:ℝ) ≤ _) z)
  have v := Finset.prod_nonneg (s:=s) (fun i _ => (exp_pos _).le.trans (l i y))
  simp only [tilted,ContinuousMap.mul_apply,ContinuousMap.prod_apply,exp_add]
  apply (mul_le_mul (g.trans (mul_le_mul_of_nonneg_right m' v)) (h _ _ e)
    (p x).le (mul_nonneg (exp_pos _).le v)).trans_eq
  ring

theorem tilt_step {i : J} (f : ∀ x, F i x ≤ 1)
    (z : 0 ≤ q) (d : prior μ A (1 - F i) = q • (1 : C(I → G,ℝ)))
    (b : i ∉ s) (t : LocalCost (tilted F s D) A K) (p : ∀ x, 0 < tilted F s D x) :
    (∫ x, tilted F (insert i s) D x ∂μ) ≤
      (1 - exp (-K)*q) * ∫ x, tilted F s D x ∂μ := by
  have l := t.expectation μ p (fun x => sub_nonneg.mpr (f x)) z d
  have e : tilted F (insert i s) D = F i * tilted F s D := by
    rw [tilted,Finset.prod_insert b,mul_assoc,tilted]
  rw [e]
  have a : (∫ x, ((1 - F i) * tilted F s D) x ∂μ) =
      (∫ x, tilted F s D x ∂μ) - ∫ x, (F i * tilted F s D) x ∂μ := by
    rw [sub_mul,one_mul]
    exact integral_sub (int_cont μ _) (int_cont μ _)
  rw [← show (∫ x, ((1 - F i) * tilted F s D) x ∂μ) =
    ∫ x, (1 - F i) x * tilted F s D x ∂μ from rfl,a] at l
  linarith only [l]


theorem tilt_bound (P : J → Set I) {m : ℕ}
    (k : ∀ i, LocalCost D (P i) K) (p : ∀ x, 0 < D x)
    (l : ∀ i x, exp (-a) ≤ F i x) (u : ∀ i x, F i x ≤ 1) (z : 0 ≤ a)
    (r : ∀ i, ∃ t : Finset J, t.card ≤ m ∧ ∀ j ∉ t, Uses (P i)ᶜ (F j))
    (y : 0 ≤ q) (d : ∀ i, prior μ (P i) (1 - F i) = q • (1 : C(I → G,ℝ)))
    (v : 0 ≤ 1-exp (-(K + m*a))*q) (s : Finset J) :
    (∫ x, tilted F s D x ∂μ) ≤ (1-exp (-(K + m*a))*q)^s.card * ∫ x, D x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp [tilted]
  | @insert i s h ih =>
    obtain ⟨t,c,e⟩ := r i
    have b := tilt_cost (s := s) (k i) p l u z t c (fun j _ => e j)
    apply (tilt_step μ (u i) y (d i) h b (tilt_positive p l s)).trans
    rw [Finset.card_insert_of_notMem h,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih v


end
end Theory.WilsonResampling
