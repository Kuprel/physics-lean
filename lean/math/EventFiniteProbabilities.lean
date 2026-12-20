import math.EventFiniteBox
import math.EventGateRatio

/-!
# The finite bounds depend continuously on the chosen probabilities

Only local continuity is asserted. In particular there is no
uniform claim near zero probabilities or near the limiting phase
where the strength calculation has a small denominator.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

open Filter Topology JacobiEvolution

structure Approaches {ι : Type*} (l : Filter ι) (a : ι → Bounds) (b : Bounds) : Prop where
  low : Tendsto (fun i => (a i).low) l (𝓝 b.low)
  high : Tendsto (fun i => (a i).high) l (𝓝 b.high)
  bottom : Tendsto (fun i => (a i).bottom) l (𝓝 b.bottom)
  top : Tendsto (fun i => (a i).top) l (𝓝 b.top)

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs} {ι : Type*} {l : Filter ι}

theorem at_cos (h : Recorded p U F 0) (j : ℕ) :
    ContinuousAt Normal.cosine (p j) ∧ -1 < Normal.cosine (p j) ∧ Normal.cosine (p j) < 1 := by
  obtain ⟨Q,k,w⟩ := h.data j
  rw [w,Factor.counterPair]
  constructor
  · have v := Normal.positive_pair (U.site F h.small) Q (U.against F (2*π-0) j)
    unfold Normal.cosine Normal.response Relational.cost
    fun_prop (disch := first | exact v.1.ne' | exact v.2.ne' | exact pi_pos.ne')
  · rw [Normal.cosine_at _ k,U.vertical]
    have e := U.counter_phase F
      (show 2*π-0 ∈ Icc (0:ℝ) (2*π) by rw [sub_zero]; exact ⟨by positivity,le_rfl⟩) j
    have u := strictAntiOn_cos (show (0:ℝ) ∈ Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
      (show _ ∈ Icc (0:ℝ) π from ⟨e.1.le,e.2.le⟩) e.1
    have v := strictAntiOn_cos (show _ ∈ Icc (0:ℝ) π from ⟨e.1.le,e.2.le⟩)
      (show π ∈ Icc (0:ℝ) π from ⟨pi_pos.le,le_rfl⟩) e.2
    rw [cos_zero] at u
    rw [cos_pi] at v
    exact ⟨v,u⟩

theorem at_phase (h : Recorded p U F 0) (j : ℕ) :
    ContinuousAt Normal.phase (p j) :=
  continuous_arccos.continuousAt.comp (at_cos h j).1

theorem at_strength (h : Recorded p U F 0) : ContinuousAt Normal.strength (p 0) := by
  obtain ⟨c,w,k⟩ := at_cos h 0
  have v : 0 < (p 0).1 := by
    obtain ⟨Q,_,r⟩ := h.data 0
    rw [r]
    exact (Normal.positive_pair _ _ _).1
  have b : 1-Normal.cosine (p 0)^2 ≠ 0 := by
    exact (show 0 < 1-Normal.cosine (p 0)^2 by nlinarith only [k,w]).ne'
  have a : ContinuousAt (fun x : Normal.PairRead => Relational.cost x.1) (p 0) := by
    unfold Relational.cost
    fun_prop (disch := first | exact v.ne' | exact pi_pos.ne')
  exact (a.sub (c.pow 2)).div (continuousAt_const.sub (c.pow 2)) b

theorem reading_limit (h : Recorded p U F 0) (j : ℕ) {g : ι → Mark}
    (k : Tendsto g l (𝓝 (sample p j))) :
    Approaches l (fun i => compute (g i) j) (measured p j) := by
  have a : Tendsto (fun i => Normal.phase (g i).1/(2*π)) l (𝓝 (firstTurn p)) :=
    ((at_phase h 0).tendsto.comp k.fst_nhds).div_const _
  have b : Tendsto (fun i => Normal.phase (g i).2/(2*π)) l (𝓝 (portion p j)) :=
    ((at_phase h j).tendsto.comp k.snd_nhds).div_const _
  have u : Normal.strength (p 0) ≠ 0 := by
    rw [(h.reads 0).2.1]
    exact (div_pos F.orbit.ha F.orbit.positive).ne'
  have e : 0 < firstTurn p := h.portion_pos 0
  have z := tendsto_const_nhds (x:=(1:ℝ)) |>.div ((at_strength h).tendsto.comp k.fst_nhds) u
  have y := ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub b).div b (h.portion_pos j).ne').pow 2
  have w := ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub (a.const_mul 2)).pow 2).div
    ((a.pow 4).const_mul 4) (by positivity)
  exact ⟨z,z,y.sub ((w.add_const 1).div_const ((j:ℝ)^2)),y⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
