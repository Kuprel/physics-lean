import math.FlatEvolution
import math.RadialSignals

/-!
# Expansion and the exact observer horizon in a flat vacuum slicing
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

theorem exponential_horizon {A h : ℝ} (hA : 0 < A) (hh : 0 < h) (s : ℝ) :
    let a := fun t => A * exp (t*h)
    BddAbove (observable a s) ∧ observerRadius a s = h⁻¹ := by
  intro a
  let F := fun t : ℝ => -exp (-(t*h)) / (A*h)
  have hf (t : ℝ) (_ : t ∈ Ici s) : HasDerivAt F (1/a t) t := by
    have hd := (((((hasDerivAt_id' t).mul_const h).neg).exp).neg).div_const (A*h)
    convert! hd using 1
    simp only [Pi.neg_apply, neg_neg, one_mul, mul_neg, exp_neg, a]
    field_simp
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hh)
    simpa [Function.comp_def,F] using hl.neg.div_const (A*h)
  have hp (u : ℝ) (_ : u ∈ Ici s) : 0 < a u := mul_pos hA (exp_pos _)
  have lub := limiting_distance hp hf hlim
  refine ⟨⟨_,lub.1⟩,?_⟩
  rw [observerRadius, lub.csSup_eq (observable_nonempty a s)]
  simp only [a,F,zero_sub,neg_div,neg_neg,exp_neg]
  field_simp

theorem flat_vacuum {L : ℝ} (hL : 0 < L) {a H : ℝ → ℝ}
    (s : Solution univ L a H 0 0) (h0 : a 0 = 1) (t : ℝ) :
    a t = exp (t * √(L/3)) ∧ BddAbove (observable a t) ∧ observerRadius a t = √(3/L) := by
  have e := vacuum s h0
  refine ⟨e t,?_⟩
  have p : 0 < √(L/3) := by positivity
  have h := exponential_horizon zero_lt_one p t
  rw [funext e, show (3:ℝ)/L = (L/3)⁻¹ by rw [inv_div], sqrt_inv]
  simpa only [one_mul] using h

end
end Theory.FlatExpansion
