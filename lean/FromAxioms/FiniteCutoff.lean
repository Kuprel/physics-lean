import FromAxioms.FiniteEdge

/-!
# Independent imaginary depths and simultaneous cutoff removal

Shift the function by the part of each imaginary displacement left
over after removing a common positive depth. Uniform testing bounds
are then independent of all ratios between the depths.
-/
namespace FromAxioms.FiniteCutoff
open FiniteTube FiniteEdge
open HeatWords (domain)
open SchwartzEdge (pairing)
open TubeGrowth (series ratio)
open TwoTimeLimit (height)
open Set Filter Topology MeasureTheory Complex
noncomputable section

variable {ι : Type} [Fintype ι]

def slide (W : (ι → ℂ) → ℂ) (s : (ι → ℝ)) (z : (ι → ℂ)) := W (z + axis s)
def test (W : (ι → ℂ) → ℂ) (p : Test ι) (s : (ι → ℝ)) := ∫ x, p x * W (embed x + axis s)
def small (s : ι → ℝ) := ∀ i, s i ∈ Icc (0:ℝ) 1

variable {W : (ι → ℂ) → ℂ} {s : ι → ℝ} {r d : ℕ} {B : ℝ}

theorem norm_axis (h : small s) : ‖axis s‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simpa [axis,abs_of_nonneg (h i).1] using (h i).2

theorem hol (h : DifferentiableOn ℂ W (domain ι)) (q : small s) :
    DifferentiableOn ℂ (slide W s) (domain ι) := by
  refine h.comp (f := fun z => z + axis s) (by fun_prop) (fun z hz i => ?_)
  change (z i+axis s i).im < 0
  simp only [axis,add_im,mul_I_im,neg_re,ofReal_re]
  exact add_neg_of_neg_of_nonpos (hz i) (neg_nonpos.mpr (q i).1)

theorem move (h : Bound W d B) (p : 0 ≤ B) (q : small s) :
    Bound (slide W s) d (B*2^d) := by
  intro z y hy a u
  have k := h (z + axis s) y hy a (by
    intro i
    simp only [Pi.add_apply,axis,add_im,mul_I_im,neg_re,ofReal_re]
    linarith only [u i,(q i).1])
  rw [mul_assoc,← mul_pow]
  exact k.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith only [norm_add_le z (axis s),norm_axis q,norm_nonneg z]) d) p)

omit [Fintype ι] in
theorem split_time (s : ι → ℝ) (y : ℝ) (x : ι → ℝ) :
    point y x + axis (fun i => s i-y) = embed x + axis s := by
  funext i
  simp [coords,axis,embed]
  ring

theorem residual (s : ι → ℝ) (q : ∀ i, s i ∈ Ioc (0:ℝ) 1) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ small (fun i => s i-y) := by
  have a : axis s ∈ domain ι := by
    intro i
    simp [HeatBoundary.lower,axis,(q i).1]
  obtain ⟨y,t,k,b⟩ := depth a
  refine ⟨y,t,k,fun i => ⟨sub_nonneg.mpr ?_,(sub_le_self _ t.le).trans (q i).2⟩⟩
  simpa [axis] using (b i).le

theorem adjust (W : (ι → ℂ) → ℂ) (p : Test ι) (s : ι → ℝ) (y : ℝ) :
    test W p s = pairing (slice (slide W (fun i => s i-y))) p y := by
  simp only [test,pairing,slice,slide,split_time s y]

variable {F : ℕ → (ι → ℂ) → ℂ} {G : (ι → ℝ) → ℂ}

theorem integrable (h : Family F G r d) (p : Test ι) (s : (ι → ℝ)) (n : ℕ) :
    Integrable (fun x => p x * F n (embed x + axis s)) := by
  obtain ⟨B,_,w⟩ := h.bound
  refine (p.integrable.norm.mul_const (B*height (r*n))).mono'
    (p.continuous.mul ((h.continuous n).comp
      (embed.continuous.add continuous_const))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  change ‖p x * F n (embed x + axis s)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (w n _) (norm_nonneg _)

theorem test_sub (h : Family F G r d) (p : Test ι) (n : ℕ)
    (q : ∀ i, s i ∈ Ioc (0:ℝ) 1) :
    test (value F) p s - test (F n) p s = test (fun z => value F z - F n z) p s := by
  obtain ⟨B,b,w⟩ := growth h
  unfold test
  have j : Integrable (fun x => p x * value F (embed x + axis s)) := by
    obtain ⟨y,t,k,l⟩ := residual s q
    have m := family (hol (analytic h) l) (by positivity : 0 ≤ B*2^d) (move w b l)
    simpa only [slice,slide,split_time s y] using SchwartzEdge.integrable m p t k
  simp_rw [mul_sub]
  exact (integral_sub j (integrable h p s n)).symm

theorem error (h : Family F G r d) (p : Test ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ s : ι → ℝ, (∀ i, s i ∈ Ioc (0:ℝ) 1) →
      ‖test (value F) p s - test (F n) p s‖ ≤ K*ratio^n := by
  obtain ⟨C,c,u⟩ := FiniteEdge.uniform d p
  obtain ⟨B,b,w⟩ := tail h
  refine ⟨C*(B*2^d),by positivity,fun n s hs => ?_⟩
  obtain ⟨y,t,k,l⟩ := residual s hs
  have j : 0 ≤ B*ratio^n := by unfold ratio; positivity
  rw [test_sub h p n hs,adjust _ _ s y,mul_assoc C,mul_right_comm B]
  exact u _ _ (hol ((analytic h).sub (h.analytic n)) l) (by positivity) (move (w n) j l) y t k

theorem continuous (h : Family F G r d) (p : Test ι) (n : ℕ) : Continuous (test (F n) p) := by
  obtain ⟨B,b,w⟩ := h.bound
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have o : Continuous (axis (ι := ι)) := by unfold axis; fun_prop
  exact tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t => (integrable h p t n).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (w n _) (norm_nonneg (p x))))
    (p.integrable.norm.mul_const (B*height (r*n))) (Eventually.of_forall fun x =>
      (tendsto_const_nhds.mul (((h.continuous n).comp
        (continuous_const.add o)).tendsto s)))

theorem diagonal (W : (ι → ℂ) → ℂ) (p : Test ι) (y : ℝ) :
    test W p (fun _ => y) = pairing (slice W) p y := by
  have j (x : ι → ℝ) : embed x + axis (fun _ => y) = point y x := by
    funext i
    simp [coords,axis,embed,sub_eq_add_neg]
  simp only [test,pairing,slice,j]

def approach (ι : Type) := 𝓝[{s : ι → ℝ | ∀ i, 0 < s i}] 0

omit [Fintype ι] in
theorem diag_tendsto : Tendsto (fun y : ℝ => fun _ : ι => y) (𝓝[>] 0) (𝓝 (0:ι → ℝ)) :=
  tendsto_pi_nhds.mpr fun _ => tendsto_id.mono_left nhdsWithin_le_nhds

theorem small_near : ∀ᶠ s in 𝓝 (0:ι → ℝ), ∀ i, s i < 1 :=
  eventually_all.mpr fun i => ((continuous_apply i).tendsto (0:ι → ℝ)).eventually_lt_const
    zero_lt_one

theorem exchange (h : Family F G r d) (p : Test ι) {w : ℂ}
    (l : Tendsto (fun y : ℝ => test (value F) p (fun _ => y)) (𝓝[>] 0) (𝓝 w)) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖w - test (F n) p 0‖ ≤ K*ratio^n) ∧
    Tendsto (fun n => test (F n) p 0) atTop (𝓝 w) ∧
    Tendsto (test (value F) p) (approach ι) (𝓝 w) := by
  obtain ⟨K,k,a⟩ := error h p
  have j : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have s (n : ℕ) : ‖w - test (F n) p 0‖ ≤ K*ratio^n := by
    have m : Tendsto (fun y : ℝ => (fun _ => y)) (𝓝[>] 0) (𝓝 (0:(ι → ℝ))) :=
      diag_tendsto
    refine le_of_tendsto (l.sub (((continuous h p n).tendsto _).comp m)).norm ?_
    filter_upwards [j] with t ht using a n (fun _ => t) (fun _ => ht)
  have u := (series.mul_left K).tendsto_atTop_zero
  refine ⟨⟨K,k,s⟩,tendsto_const_nhds.congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_ u),
    Metric.tendsto_nhds.mpr ?_⟩
  · intro n
    rw [dist_eq_norm]
    exact s n
  intro ε he
  obtain ⟨n,r⟩ := (u.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  have t := Metric.tendsto_nhds.mp ((continuous h p n).tendsto 0)
    (ε/3) (by positivity)
  have f : ∀ᶠ s in approach ι, ∀ i, s i ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,small_near.filter_mono nhdsWithin_le_nhds] with s hs hu
    exact fun i => ⟨hs i,(hu i).le⟩
  filter_upwards [t.filter_mono (show approach ι ≤ 𝓝 (0:ι → ℝ) from nhdsWithin_le_nhds),f]
    with y hy q
  apply lt_of_le_of_lt (dist_triangle4 _ (test (F n) p y) (test (F n) p 0) _)
  rw [dist_comm _ w]
  have m := a n y q
  have i := s n
  simp only [dist_eq_norm] at hy ⊢
  linarith only [r,hy,m,i]

/-- Any subset of depths may vanish already at finite n. No ordering or ratio is imposed. -/
theorem joint (h : Family F G r d) (p : Test ι) {w : ℂ}
    (l : Tendsto (fun n => test (F n) p 0) atTop (𝓝 w)) :
    Tendsto (fun a : ℕ × (ι → ℝ) => test (F a.1) p a.2)
      (atTop ×ˢ 𝓝[≥] (0:(ι → ℝ))) (𝓝 w) := by
  obtain ⟨K,_,b⟩ := error h p
  have aux (n m : ℕ) (s : (ι → ℝ)) (q : 0 ≤ s) (u : ∀ i, s i < 1) :
      dist (test (F n) p s) (test (F m) p s) ≤ K*ratio^n + K*ratio^m := by
    have a : Tendsto (fun t : ℝ => s + (fun _ => t)) (𝓝[>] 0) (𝓝 s) := by
      have j : Tendsto (fun t : ℝ => (fun _ => t)) (𝓝[>] 0) (𝓝 (0:(ι → ℝ))) :=
        diag_tendsto
      simpa only [add_zero] using j.const_add s
    have j (i : ℕ) := ((continuous h p i).tendsto _).comp a
    refine le_of_tendsto ((j n).dist (j m)) ?_
    have f : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t ∈ Ioc (0:ℝ) (1-s i) :=
      eventually_all.mpr fun i => Ioc_mem_nhdsGT (sub_pos.mpr (u i))
    filter_upwards [f] with t ht
    have x : ∀ i, (s + (fun _ : ι => t) : ι → ℝ) i ∈ Ioc (0:ℝ) 1 := fun i =>
      ⟨add_pos_of_nonneg_of_pos (q i) (ht i).1,by change s i+t ≤ 1; linarith only [(ht i).2]⟩
    apply (dist_triangle _ (test (value F) p (s+(fun _ => t))) _).trans
    rw [dist_comm _ (test (value F) _ _),dist_eq_norm,dist_eq_norm]
    exact add_le_add (b n _ x) (b m _ x)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have j := (series.mul_left K).tendsto_atTop_zero.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))
  obtain ⟨m,a,c⟩ := (j.and (Metric.tendsto_nhds.mp l (ε/4) (by positivity))).exists
  have k : ∀ᶠ s in 𝓝[≥] (0:(ι → ℝ)), dist (test (F m) p s) (test (F m) p 0) < ε/4 ∧
      0 ≤ s ∧ ∀ i, s i < 1 := by
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp
      ((continuous h p m).tendsto 0) (ε/4) (by positivity) |>.filter_mono nhdsWithin_le_nhds,
      small_near.filter_mono nhdsWithin_le_nhds] with s hs ha hb
    exact ⟨ha,hs,hb⟩
  filter_upwards [j.prod_mk k] with z hz
  obtain ⟨r,f,q,u⟩ := hz
  apply lt_of_le_of_lt (dist_triangle4 _ (test (F m) p z.2) (test (F m) p 0) _)
  linarith only [aux z.1 m z.2 q u,r,f,a,c]

theorem boundary (h : Family F G r d) :
    ∃ L : Test ι →L[ℂ] ℂ, ∀ p : Test ι,
      (∃ K : ℝ, 0 ≤ K ∧ ∀ n, ‖L p - test (F n) p 0‖ ≤ K*ratio^n) ∧
      Tendsto (fun n => test (F n) p 0) atTop (𝓝 (L p)) ∧
      Tendsto (test (value F) p) (approach ι) (𝓝 (L p)) ∧
      Tendsto (fun a : ℕ × (ι → ℝ) => test (F a.1) p a.2)
        (atTop ×ˢ 𝓝[≥] (0:ι → ℝ)) (𝓝 (L p)) := by
  obtain ⟨_,b,g⟩ := growth h
  obtain ⟨L,l⟩ := FiniteEdge.boundary (analytic h) b g
  refine ⟨L,fun p => ?_⟩
  have t := l p
  simp_rw [← diagonal] at t
  obtain ⟨e,c,a⟩ := exchange h p t
  exact ⟨e,c,a,joint h p c⟩

end
end FromAxioms.FiniteCutoff
