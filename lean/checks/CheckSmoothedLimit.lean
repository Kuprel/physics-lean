import math.SmoothedLimitAgree

/-!
# Smooth sources are stable when separated tables converge entry by entry
-/
namespace CheckSmoothedLimit
set_option autoImplicit false
open Theory Theory.EuclideanWord Filter Topology SpatialSource
open scoped Real InnerProductSpace

/-- A finite time average of the real-time evolution is a continuous function of the step. -/
example {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Sample X E} (m : M.Cyclic) (a b : ℝ) (x : E) :
    M.cc (average a b) x = ∫ t in a..b, (Sample.time m).U (-t) x :=
  Sample.average_apply m a b x

/-- One superposition of slice words, chosen from the source alone, reproduces the smooth
response of every cyclic system with continuous probes to within any tolerance. -/
example (J : Source ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p, ∀ Q : System ℝ, ‖Sample.sources Q.cyclic J - ⟪Q.M.Ω, Q.M.svector J p⟫_ℂ‖ ≤ ε :=
  sources_near J ε hε

/-- Entrywise convergence of the separated tables gives a limit for each smooth response. -/
example (Q : ℕ → System ℝ) (s : Table ℝ)
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v) atTop (𝓝 (s v))) (J : Source ℝ) :
    ∃ z, Tendsto (fun k => Sample.sources (Q k).cyclic J) atTop (𝓝 z) :=
  sources_converge Q h J

/-- The exact tables of the even and odd pulse systems differ for every index, their smooth
responses approach a common limit, and their instantaneous probabilities are one and zero. -/
example (J : Source ℝ) :
    (∀ n, Pulse.even n ≠ Pulse.odd n) ∧
      ∃ z : ℂ, Tendsto (fun n => Sample.sources (Pulse.system (2*n)).cyclic J) atTop (𝓝 z) ∧
        Tendsto (fun n => Sample.sources (Pulse.system (2*n+1)).cyclic J) atTop (𝓝 z) ∧
        Pulse.probability 8 π = 1 ∧ Pulse.probability 9 π = 0 := by
  obtain ⟨z, a, b, c⟩ := Pulse.smooth_not_sharp J
  exact ⟨Pulse.exact_mismatch, z, a, b, (c 4).1, (c 4).2⟩

/-- Two families whose separated tables become indistinguishable have indistinguishable smooth
responses. Neither family needs to converge. -/
example (Q Q' : ℕ → System ℝ)
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v - (Q' k).M.table v) atTop (𝓝 0)) (J : Source ℝ) :
    Tendsto (fun k => Sample.sources (Q k).cyclic J - Sample.sources (Q' k).cyclic J) atTop (𝓝 0) :=
  sources_agree Q Q' h J

example (J : Source ℝ) :
    Tendsto (fun n => Sample.sources (Pulse.system (2*n)).cyclic J -
      Sample.sources (Pulse.system (2*n+1)).cyclic J) atTop (𝓝 0) :=
  Pulse.smooth_agree J

#print axioms Theory.EuclideanWord.Sample.average_apply
#print axioms Theory.EuclideanWord.vanishing_approx
#print axioms Theory.EuclideanWord.atom
#print axioms Theory.EuclideanWord.approx_integral
#print axioms Theory.EuclideanWord.approx_pulse_packet
#print axioms Theory.EuclideanWord.approx_pulse_path
#print axioms Theory.EuclideanWord.approx_dyson
#print axioms Theory.EuclideanWord.approx_out
#print axioms Theory.EuclideanWord.sources_near
#print axioms Theory.EuclideanWord.Sample.represent
#print axioms Theory.EuclideanWord.itab_tendsto
#print axioms Theory.EuclideanWord.sources_converge
#print axioms Theory.EuclideanWord.sources_tendsto
#print axioms Theory.EuclideanWord.sources_reconstructed
#print axioms Theory.EuclideanWord.Pulse.smooth_not_sharp
#print axioms Theory.EuclideanWord.itab_agree
#print axioms Theory.EuclideanWord.sources_agree
#print axioms Theory.EuclideanWord.agree_iff_sources
#print axioms Theory.EuclideanWord.Pulse.smooth_agree

end CheckSmoothedLimit
