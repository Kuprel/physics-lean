import math.WilsonForms

/-!
# Averaging the two slots of a real positive kernel

The proof only uses finite quadratic forms. Approximate the best
score for the average by a finite combination. Adding a small
multiple of one more point bounds the remaining error uniformly.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open WilsonForms WilsonForms.Combo
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {M : ℝ}

def response (μ : Measure X) (K : X → X → ℝ) (v : Combo X) :=
  ∫ x, pair K v (atom x) ∂μ

def payoff (μ : Measure X) (K : X → X → ℝ) (v : Combo X) :=
  2*response μ K v - pair K v v

omit [IsProbabilityMeasure μ] in
theorem response_finite (i : ∀ x, Integrable (K x) μ) (v : Combo X) :
    Integrable (fun x => pair K v (atom x)) μ := by
  induction v with
  | atom u => exact i u
  | sub u a w l r => exact l.sub (r.const_mul a)

theorem payoff_bdd (i : ∀ x, Integrable (K x) μ) (s : ∀ u v, K u v = K v u)
    (p : ∀ v, 0 ≤ pair K v v) (b : ∀ x, K x x ≤ M) :
    BddAbove (range (payoff μ K)) := by
  refine ⟨M,?_⟩
  rintro _ ⟨v,rfl⟩
  have f (x : X) : 2*pair K v (atom x) ≤ M + pair K v v := by
    have a := p (sub v 1 (atom x))
    rw [left,right,right,pair_symm K s (atom x) v,atom_pair] at a
    linarith only [a,b x]
  have g := integral_mono ((response_finite i v).const_mul 2) (integrable_const _) f
  rw [integral_const_mul,integral_const,probReal_univ,one_smul] at g
  exact sub_le_iff_le_add.mpr g

omit [IsProbabilityMeasure μ] in
theorem add_point (i : ∀ x, Integrable (K x) μ) (s : ∀ u v, K u v = K v u)
    (v : Combo X) (a : ℝ) (x : X) :
    payoff μ K (sub v a (atom x)) =
      payoff μ K v + 2*a*(pair K v (atom x) - ∫ y, K x y ∂μ) - a^2*K x x := by
  simp only [payoff,response,left,right,pair_symm K s (atom x) v,atom_pair]
  rw [integral_sub (response_finite i v) ((i x).const_mul a),integral_const_mul]
  ring

omit [IsProbabilityMeasure μ] in
theorem payoff_nonneg [Nonempty X] (b : BddAbove (range (payoff μ K))) :
    0 ≤ sSup (range (payoff μ K)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine le_trans ?_ (le_csSup b (mem_range_self (f:=payoff μ K) (sub (atom x) 1 (atom x))))
  simp [payoff,response,left]

end
end Theory.RadialEnergy
