import math.MassCount

/-!
# From the trace asymptotic to the invariant-mass counting law

For the scalar kernel with no overall prefactor the coefficient in the
counting law is the short-distance coefficient divided by 2304. The
forward and backward differences are taken at fixed fractional steps,
then the step tends to zero. The spectral measure may charge the cutoff.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

def approx (μ : Measure ℝ) (c h t : ℝ) :=
  factor t * change μ t c h / (2*h^2)

def fifth (a c h : ℝ) :=
  a/23040 * (10*c^3 + 30*c^2*h + 35*c*h^2 + 15*h^3)

variable {μ : Measure ℝ} {F : ℝ → ℝ} {a c h t : ℝ}

theorem fifth_eq (p : 0 < h) (a c : ℝ) :
    (a/23040*(c+2*h)^5 - 2*(a/23040*(c+h)^5) + a/23040*c^5) / (2*h^2) = fifth a c h := by
  rw [div_eq_iff (by positivity),fifth]
  ring

theorem fifth_small (a : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ 0 < 1-2*h ∧
      a/2304-ε < fifth a (1-2*h) h ∧ fifth a 1 h < a/2304+ε := by
  have j : Continuous (fun h => fifth a (1-2*h) h) := by unfold fifth; fun_prop
  have l : Continuous (fun h => fifth a 1 h) := by unfold fifth; fun_prop
  have m : Continuous (fun h : ℝ => 1-2*h) := by fun_prop
  have t : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have v : fifth a (1-2*0) 0 = a/2304 := by unfold fifth; ring
  have w : fifth a 1 0 = a/2304 := by unfold fifth; ring
  have s := (j.tendsto 0).eventually (lt_mem_nhds
    (show a/2304-ε < fifth a (1-2*0) 0 by rw [v]; linarith))
  have z := (l.tendsto 0).eventually (gt_mem_nhds
    (show fifth a 1 0 < a/2304+ε by rw [w]; linarith))
  have q := (m.tendsto 0).eventually (lt_mem_nhds (show (0:ℝ) < 1-2*0 by norm_num))
  exact (t.and (eventually_nhdsWithin_of_eventually_nhds (q.and (s.and z)))).exists

end
end Theory.MassUV
