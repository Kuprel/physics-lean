import math.SmoothedLimitTable
import math.EuclideanWordPrecision

/-!
# Smooth responses survive the removal of regulators

Take any family of cyclic systems with bounded positive probes that depend
continuously on their label. Suppose every separated imaginary-time table entry
converges. Then the normalized response to every smooth compactly supported source
converges. No rate, no equicontinuity in the probe label and no limiting system
are assumed. When a limiting system has the limiting table, the responses converge
to its response.

The two-level pulse systems show the limit of what can be said. Their smooth
responses converge to one value, while their instantaneous return probabilities
at time π stay at one for even and at zero for odd decay index.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary WightmanDomain SpatialSource MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- The vacuum entry of one superposition of slice words converges with the tables. -/
theorem packet_tendsto (Q : ι → System X) {s : Table X}
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v) l (𝓝 (s v))) (J : Source X)
    (p : Words (Option ℝ)) :
    Tendsto (fun k => ⟪(Q k).M.Ω, (Q k).M.svector J p⟫_ℂ) l (𝓝 (ptab J p s)) := by
  have e : (fun k => ⟪(Q k).M.Ω, (Q k).M.svector J p⟫_ℂ) = fun k => ptab J p (Q k).M.table :=
    funext fun k => (Q k).M.vacuum_packet (Q k).cont p
  rw [e]
  exact ptab_tendsto Q h p

/-- **Stability of smooth predictions.** If all separated table entries converge,
the response to every smooth compactly supported source converges. -/
theorem sources_converge [l.NeBot] (Q : ι → System X) {s : Table X}
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v) l (𝓝 (s v))) (J : Source X) :
    ∃ z : ℂ, Tendsto (fun k => Sample.sources (Q k).cyclic J) l (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨p, hp⟩ := sources_near J (ε/4) (by positivity)
  refine ⟨Metric.ball (ptab J p s) (ε/2), ?_, fun x hx y hy => ?_⟩
  · rw [mem_map]
    filter_upwards [Metric.tendsto_nhds.mp (packet_tendsto Q h J p) (ε/4) (by positivity)]
      with k hk
    rw [Set.mem_preimage, Metric.mem_ball]
    calc dist (Sample.sources (Q k).cyclic J) (ptab J p s)
        ≤ dist (Sample.sources (Q k).cyclic J) ⟪(Q k).M.Ω, (Q k).M.svector J p⟫_ℂ +
          dist ⟪(Q k).M.Ω, (Q k).M.svector J p⟫_ℂ (ptab J p s) := dist_triangle _ _ _
      _ < ε/4 + ε/4 := add_lt_add_of_le_of_lt (by rw [dist_eq_norm]; exact hp (Q k)) hk
      _ = ε/2 := by ring
  · rw [Metric.mem_ball] at hx hy
    calc dist x y ≤ dist x (ptab J p s) + dist y (ptab J p s) := dist_triangle_right _ _ _
      _ < ε/2 + ε/2 := add_lt_add hx hy
      _ = ε := add_halves ε

/-- With a limiting system, the limit of the responses is its response. -/
theorem sources_tendsto (Q : ι → System X) (Q₀ : System X)
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v) l (𝓝 (Q₀.M.table v))) (J : Source X) :
    Tendsto (fun k => Sample.sources (Q k).cyclic J) l (𝓝 (Sample.sources Q₀.cyclic J)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := sources_near J (ε/3) (by positivity)
  have t := packet_tendsto Q h J p
  rw [← Q₀.M.vacuum_packet Q₀.cont p] at t
  filter_upwards [Metric.tendsto_nhds.mp t (ε/3) (by positivity)] with k hk
  have a : dist (Sample.sources (Q k).cyclic J) ⟪(Q k).M.Ω, (Q k).M.svector J p⟫_ℂ ≤ ε/3 := by
    rw [dist_eq_norm]; exact hp (Q k)
  have b : dist ⟪Q₀.M.Ω, Q₀.M.svector J p⟫_ℂ (Sample.sources Q₀.cyclic J) ≤ ε/3 := by
    rw [dist_comm, dist_eq_norm]; exact hp Q₀
  calc dist (Sample.sources (Q k).cyclic J) (Sample.sources Q₀.cyclic J)
      ≤ dist (Sample.sources (Q k).cyclic J) ⟪(Q k).M.Ω, (Q k).M.svector J p⟫_ℂ +
        (dist ⟪(Q k).M.Ω, (Q k).M.svector J p⟫_ℂ ⟪Q₀.M.Ω, Q₀.M.svector J p⟫_ℂ +
          dist ⟪Q₀.M.Ω, Q₀.M.svector J p⟫_ℂ (Sample.sources Q₀.cyclic J)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε/3 + (ε/3 + ε/3) := add_lt_add_of_le_of_lt a (add_lt_add_of_lt_of_le hk b)
    _ = ε := by ring

/-- A regular limit of the tables is the table of a reconstructed theory, and the
smooth responses converge to the responses of that theory. -/
theorem sources_reconstructed [l.NeBot] (Q : ι → System X) {s : Table X}
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v) l (𝓝 (s v))) (r : Regular s) :
    ∃ a : Admissible s, ∀ J : Source X,
      Tendsto (fun k => Sample.sources (Q k).cyclic J) l (𝓝 (a.sources J)) := by
  have a : Admissible s := limit (Eventually.of_forall fun k =>
    Sample.realizable.mpr ⟨(Q k).E, inferInstance, inferInstance, inferInstance, (Q k).M,
      (Q k).cyclic, rfl⟩) (tendsto_pi_nhds.mpr h)
  refine ⟨a, fun J => ?_⟩
  let Q₀ : System X := { E := a.H, M := a.sample, cyclic := a.cyclic, cont := a.regular_iff.mp r }
  refine sources_tendsto Q Q₀ (fun v => ?_) J
  show Tendsto _ l (𝓝 (a.sample.table v))
  rw [a.reproduce]
  exact h v

namespace Pulse
open scoped Real

/-- The two-level system whose excitation decays by `exp(-n)` per step. -/
def system (n : ℕ) : System ℝ :=
  { E := V, M := model (decay n), cyclic := Pulse.cyclic (decay_pos n), cont := continuous_const }

/-- Smooth responses of the even and the odd systems approach one common limit for
every source, while the instantaneous probability at time π is one for every even
system and zero for every odd one. -/
theorem smooth_not_sharp (J : Source ℝ) :
    ∃ z : ℂ, Tendsto (fun n => Sample.sources (system (2*n)).cyclic J) atTop (𝓝 z) ∧
      Tendsto (fun n => Sample.sources (system (2*n+1)).cyclic J) atTop (𝓝 z) ∧
      ∀ n, probability (2*n) π = 1 ∧ probability (2*n+1) π = 0 := by
  obtain ⟨z, hz⟩ := sources_converge system (fun v => tendsto_pi_nhds.mp limiting v) J
  refine ⟨z, hz.comp (tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id),
    hz.comp (tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id),
    fun n => ⟨bright n, dark n⟩⟩

end Pulse

end
end Theory.EuclideanWord
