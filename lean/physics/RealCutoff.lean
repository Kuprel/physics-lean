import math.RealCutoff
import physics.UniformEdge

/-!
# Interchanging clipping and the real boundary

Displace both arguments by their minimum depth, then absorb the
remaining displacement in the holomorphic function. The tested error
estimate is independent of the ratio of the two depths.
-/
namespace Theory.RealCutoff
open TubeTail TubeEdge SchwartzEdge HeatInsertions TubeGrowth TwoTimeLimit
open Set Filter Topology MeasureTheory Complex
noncomputable section

variable {W : Pair → ℂ} {s : Times} {d : ℕ} {B : ℝ}

variable {F : ℕ → Pair → ℂ} {G : ℝ → ℝ → ℂ}

theorem error (h : Approx F G) (e : Estimate F G d) (p : Test) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ s : Times, s.1 ∈ Ioc (0:ℝ) 1 →
      s.2 ∈ Ioc (0:ℝ) 1 → ‖test (value F) p s - test (F n) p s‖ ≤ K*ratio^n := by
  obtain ⟨C,c,u⟩ := UniformEdge.uniform d p
  obtain ⟨B,b,w⟩ := tail h e
  refine ⟨C*(B*2^d),by positivity,fun n s hs ht => ?_⟩
  let y := min s.1 s.2
  have t : 0 < y := lt_min hs.1 ht.1
  have k : y ≤ 1 := (min_le_left s.1 s.2).trans hs.2
  have q : small s := ⟨Ioc_subset_Icc_self hs,Ioc_subset_Icc_self ht⟩
  have l : small (s.1-y,s.2-y) := residual s q
  have j : 0 ≤ B*ratio^n := by unfold ratio; positivity
  rw [test_sub h (polynomial h e) p n q hs.1 ht.1,adjust _ _ s y,mul_assoc C,mul_right_comm B]
  exact u _ _ (hol ((TwoTimeLimit.analytic h).sub (h.analytic n)) l)
    (by positivity) (move (w n) j l) y t k

theorem exchange (h : Approx F G) (e : Estimate F G d) (p : Test) {w : ℂ}
    (l : Tendsto (fun y : ℝ => test (value F) p (y,y)) (𝓝[>] 0) (𝓝 w)) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖w - test (F n) p 0‖ ≤ K*ratio^n) ∧
    Tendsto (fun n => test (F n) p 0) atTop (𝓝 w) ∧
    Tendsto (test (value F) p) approach (𝓝 w) := by
  obtain ⟨K,k,a⟩ := error h e p
  have j : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have s (n : ℕ) : ‖w - test (F n) p 0‖ ≤ K*ratio^n := by
    have m : Tendsto (fun y : ℝ => (y,y)) (𝓝[>] 0) (𝓝 (0:Times)) :=
      (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (l.sub (((continuous h p n).tendsto _).comp m)).norm ?_
    filter_upwards [j] with t ht using a n (t,t) ht ht
  have u := (series.mul_left K).tendsto_atTop_zero
  refine ⟨⟨K,k,s⟩,tendsto_const_nhds.congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_ u),
    Metric.tendsto_nhds.mpr ?_⟩
  · intro n
    rw [dist_eq_norm]
    exact s n
  intro ε he
  obtain ⟨n,r⟩ := (u.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  have t := Metric.tendsto_nhds.mp (((continuous h p n).tendsto _).mono_left approach_le)
    (ε/3) (by positivity)
  filter_upwards [t,j.prod_mk j] with y hy q
  apply lt_of_le_of_lt (dist_triangle4 _ (test (F n) p y) (test (F n) p 0) _)
  rw [dist_comm _ w]
  have m := a n y q.1 q.2
  have i := s n
  simp only [dist_eq_norm] at hy ⊢
  linarith only [r,hy,m,i]

/-- Both depths may vanish already at finite n. No ordering or ratio is imposed. -/
theorem joint (h : Approx F G) (e : Estimate F G d) (p : Test) {w : ℂ}
    (l : Tendsto (fun n => test (F n) p 0) atTop (𝓝 w)) :
    Tendsto (fun a : ℕ × Times => test (F a.1) p a.2)
      (atTop ×ˢ 𝓝[≥] (0:Times)) (𝓝 w) := by
  obtain ⟨K,_,b⟩ := error h e p
  have aux (n m : ℕ) (s : Times) (q : 0 ≤ s) (u : s.1 < 1) (v : s.2 < 1) :
      dist (test (F n) p s) (test (F m) p s) ≤ K*ratio^n + K*ratio^m := by
    have a : Tendsto (fun t : ℝ => s + (t,t)) (𝓝[>] 0) (𝓝 s) := by
      have j : Tendsto (fun t : ℝ => (t,t)) (𝓝[>] 0) (𝓝 (0:Times)) :=
        (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using j.const_add s
    have j (i : ℕ) := ((continuous h p i).tendsto _).comp a
    refine le_of_tendsto ((j n).dist (j m)) ?_
    filter_upwards [self_mem_nhdsWithin,
      Ioc_mem_nhdsGT (sub_pos.mpr u),Ioc_mem_nhdsGT (sub_pos.mpr v)] with t ht l r
    have x : (s + (t,t)).1 ∈ Ioc (0:ℝ) 1 :=
      ⟨add_pos_of_nonneg_of_pos q.1 ht,by change s.1+t ≤ 1; linarith only [l.2]⟩
    have y : (s + (t,t)).2 ∈ Ioc (0:ℝ) 1 :=
      ⟨add_pos_of_nonneg_of_pos q.2 ht,by change s.2+t ≤ 1; linarith only [r.2]⟩
    apply (dist_triangle _ (test (value F) p (s+(t,t))) _).trans
    rw [dist_comm _ (test (value F) _ _),dist_eq_norm,dist_eq_norm]
    exact add_le_add (b n _ x y) (b m _ x y)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have j := (series.mul_left K).tendsto_atTop_zero.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))
  obtain ⟨m,a,c⟩ := (j.and (Metric.tendsto_nhds.mp l (ε/4) (by positivity))).exists
  have k : ∀ᶠ s in 𝓝[≥] (0:Times), dist (test (F m) p s) (test (F m) p 0) < ε/4 ∧
      0 ≤ s ∧ s.1 < 1 ∧ s.2 < 1 := by
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp
      ((continuous h p m).tendsto 0) (ε/4) (by positivity) |>.filter_mono nhdsWithin_le_nhds,
      ((continuous_fst.tendsto (0:Times)).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show (0:Times).1 < 1 from zero_lt_one)),
      ((continuous_snd.tendsto (0:Times)).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show (0:Times).2 < 1 from zero_lt_one))] with s hs ha hb hc
    exact ⟨ha,hs,hb,hc⟩
  filter_upwards [j.prod_mk k] with z hz
  obtain ⟨r,f,q,u,v⟩ := hz
  apply lt_of_le_of_lt (dist_triangle4 _ (test (F m) p z.2) (test (F m) p 0) _)
  linarith only [aux z.1 m z.2 q u v,r,f,a,c]

end
end Theory.RealCutoff
