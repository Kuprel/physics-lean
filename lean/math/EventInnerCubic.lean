import math.EventSphericalSize

/-!
# A cubic continuation matched through the second derivative

At squared radius s the original data are (f,a,j). Moving inward
by t, the cubic coefficient c is free. The two energy inequalities
respond with opposite coefficients of c at first order. A positive
density prevents both inequalities from being equalities at once.
-/
namespace Theory.EventGeometry.Spherical.Cubic
noncomputable section
open Real Set Filter Topology

def value (f a j c t : ℝ) := f - a*t + j*t^2/2 + c*t^3
def first (a j c t : ℝ) := a - j*t - 3*c*t^2
def second (j c t : ℝ) := j + 6*c*t

def plus (s j c t : ℝ) := 12*s^2*c-5*s*j+(5*j/2-27*s*c)*t+14*c*t^2
def minus (s a j c t : ℝ) := 6*a+9*s*j-12*s^2*c+(39*s*c-15*j/2)*t-28*c*t^2

def coeffD (s f a j c t : ℝ) :=
  densityTerm (s-t) (value f a j c t) (first a j c t)
def coeffT (s a j c t : ℝ) :=
  pressureTerm (s-t) (first a j c t) (second j c t)

theorem change_plus (s f a j c t : ℝ) :
    coeffD s f a j c t + coeffT s a j c t =
    densityTerm s f a + pressureTerm s a j + t * plus s j c t := by
  unfold coeffD coeffT plus densityTerm pressureTerm value first second
  ring

theorem change_minus (s f a j c t : ℝ) :
    coeffD s f a j c t - coeffT s a j c t =
    densityTerm s f a - pressureTerm s a j + t * minus s a j c t := by
  unfold coeffD coeffT minus densityTerm pressureTerm value first second
  ring

def Safe (s f a j c t : ℝ) : Prop :=
  value f a j c t < 1 ∧ 0 < first a j c t ∧ second j c t < 0 ∧
  (0 < coeffD s f a j c t + coeffT s a j c t ∨ 0 < plus s j c t) ∧
  (0 < coeffD s f a j c t - coeffT s a j c t ∨ 0 < minus s a j c t)

theorem Safe.energy {s f a j c t : ℝ} (h : Safe s f a j c t)
    (p : 0 ≤ densityTerm s f a + pressureTerm s a j)
    (m : pressureTerm s a j ≤ densityTerm s f a) (k : 0 ≤ t) :
    0 ≤ coeffD s f a j c t ∧ 0 ≤ coeffD s f a j c t + coeffT s a j c t ∧
    coeffT s a j c t ≤ coeffD s f a j c t := by
  have u : 0 ≤ coeffD s f a j c t + coeffT s a j c t := by
    rcases h.2.2.2.1 with g|g
    · exact g.le
    · rw [change_plus]
      exact add_nonneg p (mul_nonneg k g.le)
  have v : coeffT s a j c t ≤ coeffD s f a j c t := by
    apply sub_nonneg.mp
    rcases h.2.2.2.2 with g|g
    · exact g.le
    · rw [change_minus]
      exact add_nonneg (sub_nonneg.mpr m) (mul_nonneg k g.le)
  exact ⟨by linarith only [u,v],u,v⟩

theorem choose_coefficient (G : Exterior) (d : 0 < G.D G.h) :
    ∃ c : ℝ, Safe G.h (G.F G.h) (G.A G.h) (G.J G.h) c 0 := by
  have y := G.hh
  have at_zero (c : ℝ) :
      Safe G.h (G.F G.h) (G.A G.h) (G.J G.h) c 0 ↔
      (0 < G.D G.h + G.T G.h ∨ 0 < 12*G.h^2*c - 5*G.h*G.J G.h) ∧
      (0 < G.D G.h - G.T G.h ∨ 0 < 6*G.A G.h+9*G.h*G.J G.h-12*G.h^2*c) := by
    simp [Safe,plus,minus,coeffD,coeffT,value,first,second,Exterior.D,Exterior.T,
      G.horizon,G.rising G.h le_rfl,G.falling G.h le_rfl]
  by_cases u : 0 < G.D G.h + G.T G.h
  · refine ⟨(6*G.A G.h+9*G.h*G.J G.h-1)/(12*G.h^2),
      (at_zero _).mpr ⟨Or.inl u,Or.inr ?_⟩⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  · have e : 0 < G.D G.h - G.T G.h := by linarith only [u,d]
    refine ⟨(1+5*G.h*G.J G.h)/(12*G.h^2),(at_zero _).mpr ⟨Or.inr ?_,Or.inl e⟩⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith

end
end Theory.EventGeometry.Spherical.Cubic
