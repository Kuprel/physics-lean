import FromAxioms.WilsonFrequency

/-!
# Filtering a field product at ordered imaginary times

Take a common real time shift with any nondecreasing profile. A step
profile moves the right block of the word. Exponential clustering is
needed only on purely imaginary times, with constants allowed to depend
on the configuration. Holomorphy and boundedness on separated slices
extend the spectral cancellation to arbitrary real offsets.

-/

set_option autoImplicit false

namespace FromAxioms.WilsonTube
open MeasureTheory Set Filter Complex WilsonFrequency
open scoped Topology Real FourierTransform SchwartzMap
noncomputable section

variable {n : ℕ} {W : (Fin n → ℂ) → ℂ} {v : Fin n → ℝ} {m : ℝ}

def tube (n : ℕ) : Set (Fin n → ℂ) := {z | StrictMono fun i => (z i).im}

def spaced (δ : ℝ) (y : Fin n → ℝ) : Prop := ∀ i j, i < j → δ ≤ y j - y i

theorem spaced_strict {δ : ℝ} {y : Fin n → ℝ} (hd : 0 < δ) (hy : spaced δ y) :
    StrictMono y := fun i j hij => sub_pos.mp (hd.trans_le (hy i j hij))

theorem tube_open (n : ℕ) : IsOpen (tube n) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change ∀ᶠ w in 𝓝 z, ∀ ⦃i j : Fin n⦄, i < j → (w i).im < (w j).im
  simp only [eventually_all]
  exact fun i j h => (isOpen_lt (continuous_im.comp (continuous_apply i))
    (continuous_im.comp (continuous_apply j))).mem_nhds (hz h)

/-- On a short real interval the minimum spacing remains positive,
also for the zero- and one-point functions. -/
theorem near_order (x y : Fin n → ℝ) (hy : StrictMono y) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∃ r : ℝ, 0 < r ∧
      ∀ t : ℝ, |t| < r → spaced δ (fun i => y i + t*x i) := by
  have a : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : Fin n, i < j → δ < y j - y i := by
    simp only [eventually_all]
    exact fun _ _ h => (gt_mem_nhds (sub_pos.mpr (hy h))).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (ge_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with δ h k using ⟨h,k⟩
  obtain ⟨δ,ha,hd⟩ := (a.and h).exists
  have a' : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin n, i < j →
      δ ≤ (y j + t*x j) - (y i + t*x i) := by
    simp only [eventually_all]
    intro i j h
    have c : Continuous (fun t : ℝ => (y j + t*x j) - (y i + t*x i)) := by fun_prop
    exact (c.continuousAt.eventually (le_mem_nhds (by simpa using ha i j h)))
  obtain ⟨r,hr,rb⟩ := Metric.eventually_nhds_iff.mp a'
  exact ⟨δ,hd,r,hr,fun t ht => rb (by simpa [Real.dist_eq] using ht)⟩

/-- Uniformity is only required at a fixed minimum vertical spacing. -/
def BoundedSlices (W : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ δ ∈ Ioc (0:ℝ) 1, ∃ A : ℝ, ∀ z : Fin n → ℂ,
    spaced δ (fun i => (z i).im) → ‖W z‖ ≤ A

def EuclideanDecay (W : (Fin n → ℂ) → ℂ) (v : Fin n → ℝ) (m : ℝ) : Prop :=
  ∀ y : Fin n → ℝ, StrictMono y → ∃ c : ℂ, ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
    ‖W (fun i => ((y i + s*v i : ℝ):ℂ) * I) - c‖ ≤ C * Real.exp (-m*s)

/-- Displace the insertions along a nondecreasing real profile.
A step from zero to one separates two successive blocks. -/
def line (y v : Fin n → ℝ) (z : ℂ) (i : Fin n) := (y i:ℂ)*I + z*(v i:ℂ)

theorem line_spaced {δ : ℝ} {y : Fin n → ℝ} (hy : spaced δ y)
    (hv : Monotone v) {z : ℂ} (hz : z ∈ upper) :
    spaced δ (fun i => (line y v z i).im) := by
  intro i j hij
  simp only [line,add_im,I_im,I_re,ofReal_re,mul_im,ofReal_im,mul_zero,zero_add,mul_one,add_zero]
  linarith [hy i j hij,mul_le_mul_of_nonneg_left (hv hij.le) (show 0 ≤ z.im from hz)]

theorem point_filter (d : DifferentiableOn ℂ W (tube n))
    (b : BoundedSlices W) (hm : 0 < m)
    (hv : Monotone v) {ψ : 𝓢(ℝ,ℂ)} (h : InWindow m ψ)
    (y : Fin n → ℝ) (hy : StrictMono y)
    (c : ∃ a : ℂ, ∃ D : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖W (fun i => ((y i + s*v i : ℝ):ℂ) * I) - a‖ ≤ D * Real.exp (-m*s)) :
    (∫ t : ℝ, 𝓕 ψ t * W (line y v t)) = 0 := by
  obtain ⟨δ,hd,r,hr,k⟩ := near_order 0 y hy
  have hy' : spaced δ y := by simpa using k 0 (by simpa using hr)
  obtain ⟨A,ha⟩ := b δ hd
  obtain ⟨a,D,hi⟩ := c
  refine annihilates (f := W ∘ line y v) (A := A) (C := D) (c := a) hm h ?_
    (fun z hz => ha _ (line_spaced hy' hv hz)) ?_
  · intro z hz
    apply DifferentiableAt.comp z (d.differentiableAt ((tube_open n).mem_nhds
      (show line y v z ∈ tube n from spaced_strict hd.1 (line_spaced hy' hv hz))))
    exact differentiableAt_pi.mpr fun i => by unfold line; fun_prop
  · intro s hs
    have e : line y v (s*I) = fun i => ((y i + s*v i : ℝ):ℂ)*I := by
      funext i
      unfold line
      push_cast
      ring
    rw [Function.comp_apply,e]
    exact hi s hs


theorem euclidean_filter (d : DifferentiableOn ℂ W (tube n))
    (b : BoundedSlices W) (c : EuclideanDecay W v m) (hm : 0 < m)
    (hv : Monotone v) {ψ : 𝓢(ℝ,ℂ)} (h : InWindow m ψ)
    (y : Fin n → ℝ) (hy : StrictMono y) :
    (∫ t : ℝ, 𝓕 ψ t * W (line y v t)) = 0 :=
  point_filter d b hm hv h y hy (c y hy)

/-- Vary the individual time coordinates while keeping the block
displacement real. For real z all starting times are purely imaginary. -/
def pencil (x y v : Fin n → ℝ) (z : ℂ) (t : ℝ) (i : Fin n) :=
  ((y i : ℂ) + z * (x i : ℂ)) * I + (t:ℂ) * (v i:ℂ)

theorem pencil_height (x y v : Fin n → ℝ) (z : ℂ) (t : ℝ) (i : Fin n) :
    (pencil x y v z t i).im = y i + z.re*x i := by
  simp [pencil]

theorem pencil_diff (d : DifferentiableOn ℂ W (tube n)) (b : BoundedSlices W)
    {r δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) (x y v : Fin n → ℝ)
    (s : ∀ u : ℝ, |u| < r → spaced δ (fun i => y i + u*x i))
    (φ : 𝓢(ℝ,ℂ)) :
    DifferentiableOn ℂ (fun z => ∫ t : ℝ, φ t * W (pencil x y v z t))
      {z : ℂ | |z.re| < r} := by
  let S := {z : ℂ | |z.re| < r}
  have op : IsOpen S := isOpen_lt continuous_re.abs continuous_const
  have a (z : ℂ) (hz : z ∈ S) (t : ℝ) :
      spaced δ (fun i => (pencil x y v z t i).im) := by
    simp_rw [pencil_height]
    exact s z.re hz
  have u (z : ℂ) (hz : z ∈ S) (t : ℝ) :
      DifferentiableAt ℂ W (pencil x y v z t) := d.differentiableAt
    ((tube_open n).mem_nhds (spaced_strict hd.1 (a z hz t)))
  obtain ⟨A,hA⟩ := b δ hd
  intro z hz
  refine (analytic_integral (F := fun w t => φ t * W (pencil x y v w t))
    (op.mem_nhds hz) ?_ ?_ (φ.integrable.norm.mul_const A) ?_).differentiableWithinAt
  · intro w hw
    refine (φ.continuous.mul (continuous_iff_continuousAt.mpr fun t =>
      (u w hw t).continuousAt.comp (f := pencil x y v w) ?_)).aestronglyMeasurable
    exact continuousAt_pi.mpr fun i => by unfold pencil; fun_prop
  · intro t w hw
    apply DifferentiableAt.const_mul
    exact (u w hw t).comp w (differentiableAt_pi.mpr fun i => by unfold pencil; fun_prop)
  · intro t w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA _ (a w hw t)) (norm_nonneg _)

theorem pencil_identity {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {z : ℂ | |z.re| < r})
    (hw : ∀ u : ℝ, |u| < r → f u = 0) : f (-I) = 0 := by
  let S := {z : ℂ | |z.re| < r}
  have op : IsOpen S := isOpen_lt continuous_re.abs continuous_const
  have co : Convex ℝ S := by
    have e : S = {z : ℂ | -r < z.re} ∩ {z : ℂ | z.re < r} := by
      ext z
      exact (show |z.re| < r ↔ -r < z.re ∧ z.re < r from abs_lt)
    rw [e]
    exact (convex_halfSpace_gt reLm.isLinear _).inter (convex_halfSpace_lt reLm.isLinear _)
  have a : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have e : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t = 0 := by
    have u : ∀ᶠ t : ℝ in 𝓝 0, |t| < r :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
    exact (u.filter_mono nhdsWithin_le_nhds).mono hw
  exact ((hd.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (0:ℂ))) co.isPreconnected (show (0:ℂ) ∈ S by simpa [S] using hr)
    (a.frequently e.frequently)) (show -I ∈ S by simpa [S] using hr)

theorem propagate (d : DifferentiableOn ℂ W (tube n)) (b : BoundedSlices W)
    {φ : 𝓢(ℝ,ℂ)} (c : ∀ y : Fin n → ℝ, StrictMono y →
      (∫ t : ℝ, φ t * W (line y v t)) = 0)
    (x y : Fin n → ℝ) (hy : StrictMono y) :
    (∫ t : ℝ, φ t * W (fun i => ((x i + t*v i : ℝ):ℂ) + (y i:ℂ)*I)) = 0 := by
  obtain ⟨δ,hd,r,hr,k⟩ := near_order x y hy
  have a (t : ℝ) :
      pencil x y v (-I) t = fun i => ((x i + t*v i : ℝ):ℂ) + (y i:ℂ)*I := by
    funext i
    unfold pencil
    push_cast
    linear_combination -(x i:ℂ) * I_sq
  simp_rw [← a]
  apply pencil_identity hr (pencil_diff d b hd x y v k φ)
  intro s hs
  have e (t : ℝ) : pencil x y v s t = line (fun i => y i + s*x i) v t := by
    funext i
    simp [pencil,line]
  simp_rw [e]
  exact c _ (spaced_strict hd.1 (k s hs))

/-- At any ordered imaginary heights and arbitrary real times,
the detector integral of the wave vanishes. Decay is only needed
on the purely Euclidean configurations. -/
theorem tube_filter (d : DifferentiableOn ℂ W (tube n)) (b : BoundedSlices W)
    (c : EuclideanDecay W v m) (hm : 0 < m) (hv : Monotone v)
    {ψ : 𝓢(ℝ,ℂ)} (h : InWindow m ψ)
    (x y : Fin n → ℝ) (hy : StrictMono y) :
    (∫ t : ℝ, 𝓕 ψ t * W (fun i => ((x i + t*v i : ℝ):ℂ) + (y i:ℂ)*I)) = 0 :=
  propagate d b (euclidean_filter d b c hm hv h) x y hy

end
end FromAxioms.WilsonTube
