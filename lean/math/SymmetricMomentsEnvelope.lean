import math.SymmetricMomentsBalance

/-!
# The sharp inequality at arbitrary real spacings

Write A and B for the geometric means of the two moments at distances
a and b, divided by the central mass. For 0 < a < b the lower envelope
is B ≥ cosh((b/a) arcosh A).
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {w X : Ω → ℝ} {a b t L R U V M : ℝ}

def boundary (a b x : ℝ) := cosh (b * (arcosh x / a))

theorem Sample.minimum_one (s : Sample μ w X t L R) (p : 0 < t) (l : 0 < L) (r : 0 < R)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) :
    (∫ x, w x ∂μ) ≤ √(L*R) := by
  obtain ⟨z,e⟩ := s.attain p l r
  rw [← e]
  refine integral_mono_ae i (s.finite z) ?_
  filter_upwards [h] with x hx
  exact le_mul_of_one_le_right hx (one_le_cosh _)

theorem tangent_average (j : Sample μ w X a L R) (k : Sample μ w X b U V)
    (p : 0 < a) (q : a < b) (r : 0 < t)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) (z : ℝ) :
    cosh (b*t)*(∫ x, w x ∂μ) + slope a b t *
        ((∫ x, centered w X a z x ∂μ) - cosh (a*t)*(∫ x, w x ∂μ)) ≤
      ∫ x, centered w X b z x ∂μ := by
  have d : Integrable (fun x => centered w X a z x - cosh (a*t)*w x) μ :=
    (j.finite z).sub (i.const_mul _)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub (j.finite z)
    (i.const_mul _),← integral_const_mul,← integral_add (i.const_mul _)
    (d.const_mul _)]
  refine integral_mono_ae ((i.const_mul _).add (d.const_mul _)) (k.finite z) ?_
  filter_upwards [h] with x hx
  simp only [centered]
  linarith only [mul_le_mul_of_nonneg_left (tangent p q r (X x-z)) hx]

theorem envelope (j : Sample μ w X a L R) (k : Sample μ w X b U V)
    (p : 0 < a) (q : a < b) (l : 0 < L) (r : 0 < R) (u : 0 < U) (v : 0 < V)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) (m : 0 < M) (e : (∫ x, w x ∂μ) = M) :
    boundary a b (√(L*R)/M) ≤ √(U*V)/M := by
  have o := j.minimum_one p l r i h
  rw [e] at o
  have y : 1 ≤ √(L*R)/M := (one_le_div m).mpr o
  rcases y.eq_or_lt with f|f
  · have d := k.minimum_one (p.trans q) u v i h
    rw [e] at d
    rw [← f,boundary,arcosh_zero,zero_div,mul_zero,cosh_zero]
    exact (one_le_div m).mpr d
  let t := arcosh (√(L*R)/M)/a
  have pt : 0 < t := div_pos (arcosh_pos f) p
  have c : cosh (a*t)*M = √(L*R) := by
    unfold t
    rw [mul_div_cancel₀ _ p.ne',cosh_arcosh y,div_mul_cancel₀ _ m.ne']
  obtain ⟨z,d⟩ := k.attain (p.trans q) u v
  have g := tangent_average j k p q pt i h z
  rw [e,d,c] at g
  exact (le_div_iff₀ m).mpr ((le_add_of_nonneg_right
    (mul_nonneg (slope_pos p q pt).le (sub_nonneg.mpr (j.lower l r z)))).trans g)

end
end Theory.SymmetricMoments
