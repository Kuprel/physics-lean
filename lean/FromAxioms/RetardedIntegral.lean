import FromAxioms.AngularWave

/-!
# Green's formula on a finite past light cone

The integral of the wave operator reconstructs the vertex value minus
the spherical Cauchy term. The wave operator commutes with this
truncated convolution because the cone parameters have fixed bounds.
-/
namespace FromAxioms.Retarded
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real
open scoped ContDiff
variable {f g : Event → ℝ}

abbrev coneMeasure := (volume : Measure ℝ).prod solid
def domain (R : ℝ) := Icc 0 R ×ˢ rectangle
def bulk (f : Scalar) (z : Event × ℝ × Plane) := density f z.1 z.2.1 z.2.2
def cut (R : ℝ) (f : Scalar) (x : Event) :=
  (4*π)⁻¹ * ∫ z in domain R, bulk f (x,z) ∂coneMeasure

theorem compact_domain (R : ℝ) : IsCompact (domain R) := isCompact_Icc.prod compact_angles

theorem bulk_int (hf : ContDiff ℝ ∞ f) (R : ℝ) (x : Event) :
    IntegrableOn (fun z => bulk f (x,z)) (domain R) coneMeasure :=
  slice_int (H := bulk f) (compact_domain R) (fun _ _ => (smooth_density hf).contDiffAt)

theorem cut_formula (hf : ContDiff ℝ ∞ f) (R : ℝ) (x : Event) :
    cut R f x = (4*π)⁻¹ * ∫ r in Icc 0 R, source f x r := by
  rw [cut,domain,setIntegral_prod _ (bulk_int hf R x)]
  rfl

theorem boundary_zero (f : Scalar) (x : Event) :
    boundary f x 0 = 4 * π * f x := by
  have he : (∫ p in rectangle, sin p.1 ∂solid) = 4 * π := by
    simpa only [flux,sphere_density] using magnetic_flux
  simp [boundary,edge,onCone,integral_mul_const,he]

theorem representation (hf : ContDiff ℝ ∞ f) (x : Event) {R : ℝ} (hr : 0 ≤ R) :
    cut R (wave f) x = f x - (4*π)⁻¹ * boundary f x R := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := R) (f := boundary f x) (f' := fun r => -source (wave f) x r)
    (fun r _ => boundary_deriv hf x r)
    ((source_smooth (smooth_wave hf) x).continuous.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hr,← integral_Icc_eq_integral_Ioc,integral_neg,
    boundary_zero] at h
  rw [cut_formula (smooth_wave hf),neg_eq_iff_eq_neg.mp h]
  field_simp
  ring

theorem cut_smooth (hf : ContDiff ℝ ∞ f) (R : ℝ) : ContDiff ℝ ∞ (cut R f) := by
  have hs := smooth_integral (μ := coneMeasure) (H := bulk f) isOpen_univ (compact_domain R)
    (fun _ _ _ _ => (smooth_density hf).contDiffAt)
  exact contDiff_const.mul (contDiffOn_univ.mp hs)

theorem cut_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (R : ℝ) :
    cut R (f-g) = cut R f - cut R g := by
  funext x
  have he (z) : bulk (f-g) (x,z) = bulk f (x,z) - bulk g (x,z) := by
    simp [bulk,density,mul_sub]
  simp only [cut,he,Pi.sub_apply,integral_sub (bulk_int hf R x) (bulk_int hg R x),mul_sub]


theorem dx_bulk (hf : ContDiff ℝ ∞ f) (x u : Event) (z : ℝ × Plane) :
    dx (bulk f) (x,z) u = bulk (dir u f) (x,z) := by
  have h := ((hf.differentiable (by simp) (onCone x z.1 z.2)).hasFDerivAt.comp
    (f := fun y : Event => onCone y z.1 z.2) x
    ((hasFDerivAt_id x).add_const (z.1 • (shift z.2 - T)))).const_mul z.1
  have he := (dx_spec (H := bulk f) (x := x) (t := z)
    (smooth_density hf).contDiffAt).unique (h.const_mul (sin z.2.1))
  rw [he]
  simp [bulk,density,dir]

theorem cut_dir (hf : ContDiff ℝ ∞ f) (R : ℝ) (u : Event) :
    dir u (cut R f) = cut R (dir u f) := by
  funext x
  have hd := (under_integral (μ := coneMeasure) (H := bulk f) isOpen_univ (compact_domain R)
    (fun _ _ _ _ => (smooth_density hf).contDiffAt) (mem_univ x)).const_mul (4*π)⁻¹
  have hi : IntegrableOn (fun z => dx (bulk f) (x,z)) (domain R) coneMeasure :=
    slice_int (H := dx (bulk f)) (compact_domain R)
      (fun _ _ => dx_smooth (smooth_density hf).contDiffAt)
  unfold cut
  rw [dir,hd.fderiv,smul_apply,ContinuousLinearMap.integral_apply hi]
  simp only [dx_bulk hf,smul_eq_mul]

theorem cut_wave (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    wave (cut R f) = cut R (wave f) := by
  have h (u : Event) := smooth_dir u (smooth_dir u hf)
  simp only [wave,cut_dir hf,cut_dir (smooth_dir _ hf)]
  rw [cut_sub (f := dir T (dir T f) - dir X (dir X f) - dir Y (dir Y f))
    (((h T).sub (h X)).sub (h Y)) (h Z),cut_sub (f := dir T (dir T f) - dir X (dir X f))
    ((h T).sub (h X)) (h Y),cut_sub (h T) (h X)]


end
end FromAxioms.Retarded

/-!
# The retarded inverse and uniqueness for the scalar wave equation

It suffices that the source vanish before a fixed time. On every
neighborhood of observation events with bounded time the radial integral
then reduces to a single finite truncation. Its singular vertex needs
no separate limiting argument.
-/
namespace FromAxioms.Retarded
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real
open scoped ContDiff

def Past (t : ℝ) (f : Scalar) := ∀ x : Event, x.1 < t → f x = 0
def response (f : Scalar) (x : Event) := (4*π)⁻¹ * ∫ r in Ici 0, source f x r

variable {f g : Event → ℝ} {t R : ℝ}

theorem time (x : Event) (r : ℝ) (p : Plane) : (onCone x r p).1 = x.1 - r := by
  simp [onCone,shift,T,sub_eq_add_neg]

theorem cutoff {B : Type} [Zero B] {g : Event → B} (hc : HasCompactSupport g) :
    ∃ t : ℝ, ∀ x : Event, x.1 < t → g x = 0 := by
  obtain ⟨t,ht⟩ := hc.isCompact.bddBelow_image continuous_fst.continuousOn
  refine ⟨t,fun x hx => ?_⟩
  by_contra hn
  exact hx.not_ge (ht ⟨x,subset_closure (show x ∈ Function.support g from hn),rfl⟩)

theorem Past.grad (h : Past t f) {x : Event} (hx : x.1 < t) : fderiv ℝ f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact h y hy
  rw [he.fderiv_eq]
  exact (hasFDerivAt_const _ _).fderiv

theorem Past.dir_zero (h : Past t f) (u : Event) : Past t (dir u f) := by
  intro x hx
  rw [dir,h.grad hx]
  rfl

theorem Past.boundary_zero (h : Past t f) (x : Event) (hl : x.1 - R < t) :
    boundary f x R = 0 := by
  have hz (p : Plane) : (onCone x R p).1 < t := by rwa [time]
  simp [boundary,edge,h _ (hz _),h.dir_zero _ _ (hz _)]

theorem Past.source_zero (h : Past t f) (x : Event) (hl : x.1 - R < t) :
    source f x R = 0 := by
  have hz (p : Plane) : (onCone x R p).1 < t := by rwa [time]
  simp [source,density,h _ (hz _)]

theorem truncate (hf : ContDiff ℝ ∞ f) (h : Past t f) (x : Event) (hl : x.1 - R < t) :
    response f x = cut R f x := by
  rw [response,cut_formula hf,← integral_indicator measurableSet_Ici]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 0 R)]
  · exact setIntegral_congr_fun measurableSet_Icc fun r hr =>
      indicator_of_mem (show r ∈ Ici 0 from hr.1) _
  · intro r hr
    by_cases hn : 0 ≤ r
    · rw [indicator_of_mem (show r ∈ Ici 0 from hn)]
      have hR : R < r := lt_of_not_ge fun he => hr ⟨hn,he⟩
      exact h.source_zero x (by linarith)
    · exact indicator_of_notMem hn _

theorem local_cut (hf : ContDiff ℝ ∞ f) (h : Past t f) (x : Event) (hl : x.1 - R < t) :
    response f =ᶠ[𝓝 x] cut R f := by
  filter_upwards [(continuous_fst.sub continuous_const).continuousAt.eventually
    (gt_mem_nhds hl)] with y hy
  exact truncate hf h y hy

theorem large_radius (t : ℝ) (x : Event) : ∃ R : ℝ, 0 ≤ R ∧ x.1 - R < t :=
  ⟨max 0 (x.1-t+1),le_max_left _ _,by linarith [le_max_right (0:ℝ) (x.1-t+1)]⟩

theorem response_smooth (hf : ContDiff ℝ ∞ f) (h : Past t f) :
    ContDiff ℝ ∞ (response f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨R,_,hl⟩ := large_radius t x
  exact (cut_smooth hf R).contDiffAt.congr_of_eventuallyEq (local_cut hf h x hl)


theorem response_dir (hf : ContDiff ℝ ∞ f) (h : Past t f) (u : Event) :
    dir u (response f) = response (dir u f) := by
  funext x
  obtain ⟨R,_,hl⟩ := large_radius t x
  have hd : dir u (response f) x = dir u (cut R f) x := by
    simp only [dir,(local_cut hf h x hl).fderiv_eq]
  rw [hd,cut_dir hf,truncate (smooth_dir u hf) (h.dir_zero u) x hl]

theorem dir_local (u : Event) {x : Event} (h : f =ᶠ[𝓝 x] g) :
    dir u f =ᶠ[𝓝 x] dir u g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ he => congrArg (fun L : Event →L[ℝ] ℝ => L u) he

theorem wave_local {x : Event} (h : f =ᶠ[𝓝 x] g) : wave f x = wave g x := by
  have hd (u) : dir u (dir u f) x = dir u (dir u g) x :=
    (dir_local u (dir_local u h)).eq_of_nhds
  simp only [wave,Pi.sub_apply,hd]

theorem solves (hf : ContDiff ℝ ∞ f) (h : Past t f) : wave (response f) = f := by
  funext x
  obtain ⟨R,hr,hl⟩ := large_radius t x
  rw [wave_local (local_cut hf h x hl),cut_wave hf,representation hf x hr,
    h.boundary_zero x hl,mul_zero,sub_zero]

theorem unique_zero (hf : ContDiff ℝ ∞ f) (h : Past t f) (hw : wave f = 0) : f = 0 := by
  funext x
  obtain ⟨R,hr,hl⟩ := large_radius t x
  have he := representation hf x hr
  rw [hw,h.boundary_zero x hl] at he
  simpa [cut,bulk,density] using he.symm

def PastNull (x y : Event) := y.1 ≤ x.1 ∧ radiusSq (y.2 - x.2) = (x.1 - y.1)^2

theorem on_cone_null (x : Event) {r : ℝ} (hr : 0 ≤ r) (p : Plane) :
    PastNull x (onCone x r p) := by
  rw [PastNull,time]
  have hv : (onCone x r p).2 - x.2 = r • sphere.pos p := by simp [onCone,shift,T]
  rw [hv,sub_sub_cancel]
  refine ⟨by linarith,?_⟩
  calc
    _ = r^2 * radiusSq (sphere.pos p) := by simp [radiusSq]; ring
    _ = r^2 := by rw [sphere_radius,mul_one]

theorem causal (x : Event) (hz : ∀ y, PastNull x y → f y = 0) : response f x = 0 := by
  have hs (r : ℝ) (hr : r ∈ Ici 0) : source f x r = 0 := by
    have he (p) := hz _ (on_cone_null x hr p)
    simp [source,density,he]
  unfold response
  rw [integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ici).mono hs),mul_zero]

theorem Past.response_zero (h : Past t f) : Past t (response f) :=
  fun x hx => causal x fun y hy => h y (lt_of_le_of_lt hy.1 hx)


end
end FromAxioms.Retarded
