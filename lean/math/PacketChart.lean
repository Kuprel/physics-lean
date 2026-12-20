import math.PacketUniform
import math.PacketTransition
import math.SpatialContinuity

/-!
# Interior scalar probes with three spatial coordinates

The two bounded coordinates are x = sech² ρ and y = cos² θ. The third
is the internal angle on its real cover. The extremal profiles are
constant along both remaining three-spheres. The current is a density
with respect to the three displayed real chart coordinates and time.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology BosonLevels

abbrev Address := ℝ × ℝ × ℝ

def slice (a : ℝ) := 1 / (1 + Real.exp a)

theorem slice_range (a : ℝ) : slice a ∈ Ioo (0:ℝ) 1 := by
  unfold slice
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos a])⟩

def stage (q : Address) := move 0 q.2.2 (sample (slice q.1) (slice q.2.1))
def position (q : Address) := disk (stage q)

theorem stage_inside (q : Address) : Inside (stage q) :=
  sample_inside (slice_range q.1) (slice_range q.2.1)

theorem radius (q : Address) : ‖position q‖ < 1 := inside_disk (stage_inside q)

theorem position_explicit (q : Address) : position q =
    (Real.sqrt (slice q.1):ℂ) * (Real.sqrt (slice q.2.1) * angle q.2.2) := by
  simp only [position,disk,stage,move,sample,edge,add_zero,sub_zero]

theorem position_cont : Continuous position := by
  rw [show position = _ from funext position_explicit]
  unfold slice angle
  fun_prop (disch := intros; positivity)

theorem subdisk {K : Set Address} (h : IsCompact K) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ K ⊆ position ⁻¹' closedBall 0 r := by
  rcases K.eq_empty_or_nonempty with e|e
  · exact ⟨0,le_rfl,one_pos,by simp [e]⟩
  obtain ⟨x,_,hx⟩ := h.exists_isMaxOn e position_cont.norm.continuousOn
  refine ⟨‖position x‖,norm_nonneg _,radius x,fun y hy => ?_⟩
  rw [mem_preimage,mem_closedBall,dist_zero_right]
  exact hx hy

def ground : Fock := basis 0
def probe (q : Address) := switch ground (series (position q))
def cutoff (m : ℕ) (q : Address) := switch ground (sumModes m (position q))

theorem probe_cont : Continuous probe := by
  apply (uniformly ground).continuous.comp
  exact continuous_series.comp_continuous position_cont (fun q => by
    rw [mem_ball,dist_zero_right]
    exact radius q)

theorem cutoff_cont (m : ℕ) : Continuous (cutoff m) :=
  (uniformly ground).continuous.comp ((sumModes_cont m).comp position_cont)

theorem uniform_cutoff {K : Set Address} (h : IsCompact K) :
    TendstoUniformlyOn (fun n : ℕ => cutoff (n+1)) probe atTop K := by
  obtain ⟨r,hr,d,b⟩ := subdisk h
  have e := (uniformly ground).comp_tendstoUniformlyOn
    (((uniform_series hr d).comp position).mono b)
  exact fun u hu => (tendsto_add_atTop_nat 1).eventually (e u hu)

end
end Theory.KaluzaKlein
