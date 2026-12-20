import math.EventFinitePhase

/-!
# Certifying that exact rays satisfy a finite report

The total critical deficit controls the first observed gap and
the convergence of each later gap. This supplies an existence
check independent of numerical integration of near-critical rays.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

/-- Sufficient tests for a model to produce the given interval data.
Here v is the squared rate, z the tide label and d an upper bound on
the missing angle in turns. -/
def Reading.trigger (a : Reading) (v z d : ℝ) :=
  0 ≤ a.first ∧ a.first + d ≤ 1 ∧ v*a.first^2 ≤ (1-d-a.first)^2 ∧
  0 ≤ a.lo ∧ a.lo ≤ 1 ∧ d^2 < ((1-a.lo)^2-v*a.lo^2)*a.j^2 ∧
  0 ≤ a.hi ∧ (1-a.hi)^2 ≤ v*a.hi^2 ∧ z ∈ Icc a.zlo a.zhi

theorem initial (h : Recorded p U F 0) :
    1-missing U F < (1+spinRatio F)*firstTurn p := by
  have k := h.under 1
  rw [h.partial_eq,h.measured,Nat.cast_one,show turns p 1 = firstTurn p by
    simp [turns,firstTurn]] at k
  rw [missing,Factor.budget,sub_lt_comm,lt_div_iff₀ (by positivity)]
  linarith only [k]

theorem realizes (h : Recorded p U F 0) {a : Reading} {d : ℝ}
    (z : missing U F ≤ d) (w : a.trigger (spinRatio F ^ 2) (G.label F.x) d) :
    a.contains p := by
  obtain ⟨b,c,e,l,t,r,i,j,g⟩ := w
  have m := zero_lt_one.trans (faster F)
  have s := nonneg U F
  have y := h.portion_pos a.j
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · have q : spinRatio F*a.first ≤ 1-d-a.first := by
      rw [← mul_pow] at e
      exact le_of_sq_le_sq e (by linarith only [c])
    by_contra! k
    linarith only [k,q,z,initial h,mul_lt_mul_of_pos_left k m]
  · by_contra! k
    have f := pow_le_pow_left₀ (sub_nonneg.mpr t) (sub_le_sub_left k.le 1) 2
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y.le k.le 2) (sq_nonneg (spinRatio F))
    have v : (1-a.lo)^2-spinRatio F ^ 2*a.lo^2 ≤
        (1-portion p a.j)^2-(spinRatio F*portion p a.j)^2 := by linarith only [f,u]
    exact r.not_ge (((mul_le_mul_of_nonneg_right v (sq_nonneg (a.j:ℝ))).trans
      (h.rate_error a.j)).trans (pow_le_pow_left₀ s z 2))
  · have k : 1-a.hi ≤ spinRatio F*a.hi := by
      rw [← mul_pow] at j
      exact le_of_sq_le_sq j (mul_nonneg m.le i)
    have t' := h.estimate a.j
    rw [upper,lt_div_iff₀ y] at t'
    by_contra! l'
    linarith only [k,t',l',mul_lt_mul_of_pos_left l' m]
  · rwa [h.tag,← G.label_eq F.above.le]

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
