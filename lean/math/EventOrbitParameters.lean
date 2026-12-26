import Mathlib
import math.Irreducible

/-!
# Choosing an arbitrarily small positive density at a clock

q is the measured tangent intercept and z is the product of the
unknown squared location and the measured slope. The density
coefficient d need only be positive and sufficiently small.
-/
namespace Theory.EventGeometry.Spherical.Parameters
noncomputable section
open Real Set Filter Topology

def z (q d : ℝ) := (1-q-d)/3
def k (q d : ℝ) := (q+2*z q d)/q
def b (q d : ℝ) := d*(1+k q d)^4/(3*k q d)
def c (q d : ℝ) := 1-q-z q d-b q d/(1+k q d)^3

theorem choose {q : ℝ} (h : 0 < q) (l : q < 1) :
    ∃ d : ℝ, 0 < d ∧ 0 < z q d ∧ 0 < k q d ∧ 0 < b q d ∧ 3*b q d < c q d := by
  have o : 0 < z q 0 := by unfold z; linarith
  have p : 0 < k q 0 := div_pos (by positivity) h
  have f : ContinuousAt (z q) 0 := by unfold z; fun_prop
  have g : ContinuousAt (k q) 0 := by unfold k; fun_prop
  have i : ContinuousAt (b q) 0 := by unfold b; fun_prop (disch := positivity)
  have j : ContinuousAt (c q) 0 := by unfold c; fun_prop (disch := positivity)
  have w : 3*b q 0 < c q 0 := by simp [c,b,z]; linarith
  have gap : ∀ᶠ d in 𝓝 (0:ℝ), 3*b q d < c q d :=
    (i.const_mul (3:ℝ)).eventually_lt j w
  have r := (f.eventually (lt_mem_nhds o)).and ((g.eventually (lt_mem_nhds p)).and gap)
  obtain ⟨d,a,v,t,u⟩ := (eventually_mem_nhdsWithin.and
    (r.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).exists
  have e : 0 < d := a
  have y : 0 < k q d := t
  exact ⟨d,e,v,y,by unfold b; positivity,u⟩

end
end Theory.EventGeometry.Spherical.Parameters
