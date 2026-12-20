import math.EventOpticalParameter

/-!
# Full turns near a logarithmic singularity

This part is independent of any spacetime model. When the angular
rate has a positive simple pole, every positive angle can be traversed
in an arbitrarily short radial interval. A second coordinate changes by
a predictable amount on each such interval.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology

variable {a c d x y : ℝ} {f g F G : ℝ → ℝ}

theorem log_rate (p : a < x) :
    HasDerivAt (fun r => log (r-a)) (x-a)⁻¹ x := by
  simpa using! ((hasDerivAt_id' x).sub_const a).log (sub_pos.mpr p).ne'

private theorem between (h : ∀ r > a, HasDerivAt F (f r) r)
    (k : ∀ r > a, HasDerivAt G (g r) r) (p : a < x) (q : x < y) :
    ∃ t ∈ Ioo x y, (G y - G x) * f t = (F y - F x) * g t :=
  exists_ratio_hasDerivAt_eq_ratio_slope F f q
    (fun _ u => (h _ (p.trans_le u.1)).continuousAt.continuousWithinAt)
    (fun _ u => h _ (p.trans u.1)) G g
    (fun _ u => (k _ (p.trans_le u.1)).continuousAt.continuousWithinAt)
    (fun _ u => k _ (p.trans u.1))

theorem divergent (h : ∀ r > a, HasDerivAt F (f r) r) (b : 0 < c)
    (l : Tendsto (fun r => (r-a)*f r) (𝓝[>] a) (𝓝 c)) :
    Tendsto F (𝓝[>] a) atBot := by
  obtain ⟨u,w,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (l.eventually_const_lt (show c/2 < c by linarith))
  have lt : Tendsto (fun r => r-a) (𝓝[>] a) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi a) (continuousAt_id (x := a)).tendsto).sub_const a
    · filter_upwards [eventually_mem_nhdsWithin] using fun r (p : a < r) => show 0 < r-a from sub_pos.mpr p
  refine tendsto_atBot.2 fun M => ?_
  filter_upwards [Ioo_mem_nhdsGT w, (tendsto_log_nhdsGT_zero.comp lt).eventually
    (eventually_le_atBot ((M-F u+c/2*log (u-a))/(c/2)))] with r hr hm
  obtain ⟨t,p,e⟩ := between h (fun _ z => log_rate z) hr.1 hr.2
  have j : c/2 < (t-a)*f t := k (show t ∈ Ioo a u from ⟨hr.1.trans p.1,p.2⟩)
  have z : 0 ≤ log (u-a) - log (r-a) :=
    sub_nonneg.mpr (log_le_log (sub_pos.mpr hr.1) (by linarith [hr.2]))
  have eq := congrArg (fun v : ℝ => v * (t-a)) e
  dsimp at eq hm
  rw [mul_assoc _ (t-a)⁻¹,inv_mul_cancel₀ (sub_pos.mpr (hr.1.trans p.1)).ne',mul_one] at eq
  have m := (le_div_iff₀ (half_pos b)).mp hm
  linarith only [eq,m,mul_le_mul_of_nonneg_left j.le z]

theorem full_span (hf : ContinuousOn F (Ioi a)) (l : Tendsto F (𝓝[>] a) atBot)
    (p : a < y) (b : 0 < d) : ∃ x ∈ Ioo a y, F y-F x = d := by
  obtain ⟨r,u,v⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT p)).and
    (l.eventually (eventually_lt_atBot (F y - d)))).exists
  obtain ⟨x,w,k⟩ := intermediate_value_Ioo u.2.le
    (hf.mono (show Icc r y ⊆ Ioi a from fun _ e => u.1.trans_le e.1))
    (show F y-d ∈ Ioo (F r) (F y) from ⟨v,sub_lt_self _ b⟩)
  exact ⟨x,⟨u.1.trans w.1,w.2⟩,by linarith⟩

def Increment (a : ℝ) (G F : ℝ → ℝ) (d k : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, a < x → x < y →
    y < a+δ → G y-G x = d → |F y-F x-k| < ε

theorem increment (h : ∀ r > a, HasDerivAt F (f r) r)
    (k : ∀ r > a, HasDerivAt G (g r) r) (u : ∀ r > a, g r ≠ 0)
    (l : Tendsto (fun r => f r/g r) (𝓝[>] a) (𝓝 c)) (d : ℝ) :
    Increment a G F d (d*c) := by
  intro ε p
  obtain ⟨v,q,e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((l.const_mul d).eventually (Metric.ball_mem_nhds _ p))
  refine ⟨v-a,sub_pos.mpr q,fun x y hx hy hv z => ?_⟩
  obtain ⟨r,w,j⟩ := between h k hx hy
  have b : d*(f r/g r) ∈ Metric.ball (d*c) ε :=
    e (show r ∈ Ioo a v from ⟨hx.trans w.1,by linarith [w.2]⟩)
  rw [Metric.mem_ball,Real.dist_eq,← mul_div_assoc,← z,j,
    mul_div_cancel_right₀ _ (u _ (hx.trans w.1)),z] at b
  exact b

end
end Theory.EventGeometry.Spherical.Optics
