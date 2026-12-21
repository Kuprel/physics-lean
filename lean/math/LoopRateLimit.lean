import math.LoopDyadic

/-!
# The long-time limit as a supremum of chords

Convexity alone gives the limit of g(t)/t from an upper bound on
its dyadic slopes. No rate of convergence and no assumption on the
intermediate times are needed.
-/
namespace Theory.LoopBounds.Dyadic
noncomputable section
set_option autoImplicit false

open Set Filter Topology

variable {g : ℝ → ℝ} {x y u v : ℝ}

theorem ordered (h : ConvexOn ℝ (Ioi 0) g)
    (p : 0 < x) (a : x < y) (b : y ≤ u) (c : u < v) :
    (g y-g x)/(y-x) ≤ (g v-g u)/(v-u) := by
  have s := p.trans a
  have t := (s.trans_le b).trans c
  rcases b.eq_or_lt with e|e
  · subst u
    exact h.slope_mono_adjacent p t a c
  exact (h.slope_mono_adjacent p (s.trans e) a e).trans
    (h.slope_mono_adjacent s t e c)

theorem after (h : ConvexOn ℝ (Ioi 0) g) {n : ℕ} (a : 2*time n ≤ x) (b : x < y) :
    rate g n * (y-x) ≤ g y-g x := by
  have t := time_pos n
  have v := ordered h t (by linarith : time n < 2*time n) a b
  rw [show 2*time n-time n = time n by ring,le_div_iff₀ (sub_pos.mpr b)] at v
  exact v

theorem before (h : ConvexOn ℝ (Ioi 0) g) (f : BddAbove (range (rate g)))
    (p : 0 < x) (a : x < y) :
    g y-g x ≤ high g * (y-x) := by
  obtain ⟨n,b⟩ := (time_large.eventually (eventually_ge_atTop y)).exists
  have c := time_pos n
  have v := ordered h p a b (by linarith : time n < 2*time n)
  rw [show 2*time n-time n = time n by ring] at v
  exact (div_le_iff₀ (sub_pos.mpr a)).mp (v.trans (le_ciSup f n))

theorem line (k b : ℝ) :
    Tendsto (fun t : ℝ => (k*t+b)/t) atTop (𝓝 k) := by
  have m := (tendsto_const_nhds (x:=k)).add
    ((tendsto_const_nhds (x:=b)).div_atTop (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id))
  rw [add_zero] at m
  refine m.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t e
  field_simp

theorem limit (h : ConvexOn ℝ (Ioi 0) g) (f : BddAbove (range (rate g))) :
    Tendsto (fun t => g t / t) atTop (𝓝 (high g)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b e
    obtain ⟨n,k⟩ := ((tendsto_atTop_ciSup (rate_mono h) f).eventually
      (lt_mem_nhds e)).exists
    let s := 2*time n
    have p := time_pos n
    filter_upwards [eventually_gt_atTop s,
      (line (rate g n) (g s-rate g n*s)).eventually (lt_mem_nhds k)] with t a z
    have j : 0 < t := lt_trans (by unfold s; positivity) a
    exact z.trans_le (div_le_div_of_nonneg_right (by
      linarith only [after h (n:=n) (x:=s) le_rfl a]) j.le)
  intro b e
  filter_upwards [eventually_gt_atTop 1,
    (line (high g) (g 1-high g)).eventually (gt_mem_nhds e)] with t a z
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by
    linarith only [before h f zero_lt_one a]) (zero_le_one.trans a.le)) z

end
end Theory.LoopBounds.Dyadic
