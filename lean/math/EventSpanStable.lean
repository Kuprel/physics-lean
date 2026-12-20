import math.EventFortyEight

/-!
# Stability of the overlapping clock runs

No derivative of the inverse cosine is needed. The short gap
is strictly between zero and a half-period, so its sine remains
nonzero in a neighborhood of the actual readings.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology JacobiEvolution

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}
  {j : ℕ} {z : Extra} {t : ℝ} {a : Normal.PairRead} {ι : Type*} {l : Filter ι}

theorem cos_cont (k : Observed a U F j) : ContinuousAt Normal.cosine a := by
  obtain ⟨h,Q,_,rfl⟩ := k
  have v := Normal.positive_pair (U.site F h) Q (accumulated U F j)
  unfold read Normal.cosine Normal.response Relational.cost
  fun_prop (disch := first | exact v.1.ne' | exact v.2.ne' | exact pi_pos.ne')

theorem start_limit {g : ι → Local} (h : Recorded p U F 0)
    (u : Tendsto g l (𝓝 (packet p z j))) :
    Tendsto (fun i => start (g i)) l (𝓝 (firstTurn p)) :=
  ((Sparse.at_phase h 0).tendsto.comp u.fst_nhds.fst_nhds).div_const _

theorem run_limit {g : ι → Local} (h : Tracks U F p z j)
    (u : Tendsto g l (𝓝 (packet p z j))) :
    Tendsto (fun i => budgetAt (g i) j) l (𝓝 (budgetAt (packet p z j) j)) := by
  have a : Tendsto (fun i => Normal.phase (g i).1.2) l (𝓝 (turn p j)) :=
    (Sparse.at_phase h.1 j).tendsto.comp u.fst_nhds.snd_nhds
  have b := (cos_cont h.2.1).tendsto.comp u.snd_nhds.fst_nhds
  have c := (cos_cont h.2.2).tendsto.comp u.snd_nhds.snd_nhds
  have k := phase_range h.1 j
  have v := (sin_pos_of_pos_of_lt_pi k.1 k.2).ne'
  have s := ((b.mul ((continuous_cos.tendsto _).comp a)).sub c).div ((continuous_sin.tendsto _).comp a) v
  have m := a.const_mul (j:ℝ)
  have w := (((continuous_cos.tendsto _).comp m).mul b).add (((continuous_sin.tendsto _).comp m).mul s)
  exact (continuous_arccos.continuousAt.tendsto.comp w).div a k.1.ne'

theorem cap_limit {g : ι → ℝ} {x : ℝ} (k : Tendsto g l (𝓝 x)) (a : 0 < x) (w : 0 < t) :
    Tendsto (fun i => cap (g i) t) l (𝓝 (cap x t)) :=
  (((k.const_sub 1).pow 2).sub ((k.const_mul t).pow 2)).div
    ((k.const_mul t).const_mul 2) (by positivity)

theorem precise_limit {g : ι → ℝ} {x : ℝ} (k : Tendsto g l (𝓝 x)) (a : 0 < x) (w : 0 < t) :
    Tendsto (fun i => precision (g i) t) l (𝓝 (precision x t)) :=
  ((cap_limit k a w).pow 2).div (k.const_mul t) (by positivity)

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
