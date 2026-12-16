import FromAxioms.TimelikePerturbation

/-!
# The two linear screen tests

A parallel unit vector multiplied by 1-t/L gives derivative energy
1/L². Summing the two tests replaces the sectional curvatures by
Ric(k,k), with a nonpositive weight.
-/
namespace FromAxioms.NullVariation
open Set MeasureTheory HorizonCuts Matrix
noncomputable section
variable {L a : ℝ} {κ : ℝ → ℝ}

def test (L : ℝ) (κ : ℝ → ℝ) (t : ℝ) := (1/L)^2 - (1-t/L)^2 * κ t

def cost (a L : ℝ) (κ : ℝ → ℝ) := a + ∫ t in (0:ℝ)..L, test L κ t

theorem test_cont (h : ContinuousOn κ (Icc 0 L)) : ContinuousOn (test L κ) (Icc 0 L) := by
  unfold test
  fun_prop

theorem sum_cost {a b : ℝ} {κ ρ : ℝ → ℝ} (hl : 0 < L)
    (hk : ContinuousOn κ (Icc 0 L)) (hr : ContinuousOn ρ (Icc 0 L))
    (ric : ∀ t ∈ Icc 0 L, 0 ≤ κ t + ρ t) :
    cost a L κ + cost b L ρ ≤ a + b + 2/L := by
  have hi := (test_cont hk).intervalIntegrable_of_Icc (μ:=volume) hl.le
  have hj := (test_cont hr).intervalIntegrable_of_Icc (μ:=volume) hl.le
  have bound : (∫ t in (0:ℝ)..L, test L κ t + test L ρ t) ≤
      ∫ _ in (0:ℝ)..L, 2*(1/L)^2 := by
    apply intervalIntegral.integral_mono_on hl.le (hi.add hj) intervalIntegrable_const
    intro t ht
    unfold test
    linarith only [mul_nonneg (sq_nonneg (1-t/L)) (ric t ht)]
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    show L*(2*(1/L)^2) = 2/L by field_simp] at bound
  unfold cost
  linarith

theorem deadline {A : Screen} {K : ℝ → Screen} (hl : 0 < L)
    (hk : ∀ i, ContinuousOn (fun t => K t i i) (Icc 0 L))
    (ric : ∀ t ∈ Icc 0 L, 0 ≤ (K t).trace)
    (trapped : A.trace < 0)
    (h : ∀ i, 0 ≤ cost (A i i) L (fun t => K t i i)) : L ≤ 2/|A.trace| := by
  have e := (add_nonneg (h 0) (h 1)).trans
    (sum_cost hl (hk 0) (hk 1) (fun t ht => by simpa [trace_fin_two] using ric t ht))
  rw [← trace_fin_two] at e
  rw [abs_of_neg trapped,le_div_iff₀ (neg_pos.mpr trapped)]
  have u := (le_div_iff₀ hl).mp (show -A.trace ≤ 2/L by linarith)
  rwa [mul_comm] at u

/-- B is the contraction of the seed acceleration with k. Correct
it by a longitudinal displacement vanishing at both endpoints. -/
theorem correct {B D : ℝ → ℝ} (hl : 0 < L) (hk : ContinuousOn κ (Icc 0 L))
    (hd : ∀ t ∈ Icc 0 L, HasDerivAt B (D t) t) (hc : ContinuousOn D (Icc 0 L))
    (h0 : B 0 = -a) (hL : B L = 0) (hn : cost a L κ < 0) :
    ∃ Z U : ℝ → ℝ, Z 0 = 0 ∧ Z L = 0 ∧ (∀ t ∈ Icc 0 L, HasDerivAt Z (U t) t) ∧
      ContinuousOn U (Icc 0 L) ∧ ∀ t ∈ Icc 0 L, test L κ t + D t - 2*U t < 0 := by
  let δ := -cost a L κ/L
  have pos : 0 < δ := div_pos (neg_pos.mpr hn) hl
  have eq : δ*L = -cost a L κ := div_mul_cancel₀ _ hl.ne'
  obtain ⟨Z,U,V,hz,e⟩ := primitive hl.le (test_cont hk) δ (a/2)
  have last : Z L = 0 := by
    unfold cost at eq
    rw [sub_zero] at e
    linarith
  refine ⟨fun t => Z t+B t/2,fun t => U t+D t/2,?_,?_,?_,V.cont.add (hc.div_const 2),?_⟩
  · simp only [hz,h0]; ring
  · simp [last,hL]
  · exact fun t ht => (V.diff t ht).add ((hd t ht).div_const 2)
  intro t ht
  linarith only [V.speed t ht,pos]
end
end FromAxioms.NullVariation
