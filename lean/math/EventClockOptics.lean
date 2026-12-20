import math.EventClockMetric

/-!
# Light predictions from local clocks

One usable untimed table per site suffices under the coverage and
finite-mass hypotheses. The three predictions apply even at circular
orbits omitted from the survey. Their inputs contain no optical data.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {I : Type*} (P : I → Snapshot)

def opening (x : ℝ) := extend P intercept x / (x*(weight P x - extend P slope x))
def long (x : ℝ) := √(extend P intercept x) * (2*π/(√(weight P x) - √(extend P slope x)))
def short (x : ℝ) := √(extend P intercept x) * (2*π/(√(weight P x) + √(extend P slope x)))

namespace Survey
variable {G H : Exterior} {U : Factor G} {V : Factor H} {P : I → Snapshot}
  (f : Survey P U) (m : Isolated U)
include f m

theorem unique (g : Survey P V) (n : Isolated V) :
    f.x = g.x ∧ G.p = H.p ∧ ∀ x ≥ G.p,
      G.F x / G.A G.p = H.F x / H.A H.p ∧ U.D (√x)*G.F x = V.D (√x)*H.F x := by
  have e := (f.photon m).symm.trans (g.photon n)
  refine ⟨funext fun i => (f.location m i).symm.trans (g.location n i),e,fun x a => ?_⟩
  have v : H.p ≤ x := e ▸ a
  exact ⟨(f.profile m a).symm.trans (g.profile n v),
    (f.inverse_radial m a).symm.trans (g.inverse_radial n v)⟩

theorem light (F : Flash G) :
    opening P F.x = F.shadow ∧ long P F.x = F.longer ∧ short P F.x = F.shorter := by
  have a := F.above.le
  have w := sqrt_lt_sqrt G.hh.le (G.hp.trans F.above)
  have k := U.pos _ w
  have z := sqrt_pos.mpr k
  obtain ⟨i,j⟩ := f.derivatives m a
  simp only [opening,long,short,i,j,f.scale_at m a,Flash.shadow,Flash.longer,
    Flash.shorter,Flash.clock,Flash.ω,sqrt_mul k.le,← mul_sub,← mul_add]
  refine ⟨?_,?_,?_⟩
  · rw [mul_left_comm F.x,mul_div_mul_left _ _ k.ne']
  · field_simp
  · field_simp

theorem forecast (F : Flash G) :
    Cap (U.receives F.x F.orbit.rider) (opening P F.x) ∧
      ∀ δ ∈ Icc (0:ℝ) (2*π), Spacing (U.withMotion F δ) (long P F.x) ∧
        Spacing (U.against F δ) (short P F.x) := by
  obtain ⟨a,b,c⟩ := f.light m F
  rw [a,b,c,← U.threshold F.above]
  exact ⟨F.silhouette,fun _ p => U.delays F p⟩

theorem reconstruction :
    (∀ i, position P i = f.x i ∧ ∀ t, Seen (P i) (f.S i) t → Solver.elapsed (P i) = t) ∧
    edge P = G.p ∧
    (∀ x ≥ G.p, temporal P x = G.F x/G.A G.p ∧ radial P x = U.D (√x)*G.F x) ∧
    ∀ F : Flash G, Cap (U.receives F.x F.orbit.rider) (opening P F.x) ∧
      ∀ δ ∈ Icc (0:ℝ) (2*π), Spacing (U.withMotion F δ) (long P F.x) ∧
        Spacing (U.against F δ) (short P F.x) :=
  ⟨fun i => ⟨f.location m i,fun _ e => f.clock i e⟩,f.photon m,
    fun _ a => ⟨f.profile m a,f.inverse_radial m a⟩,f.forecast m⟩

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Clocks
