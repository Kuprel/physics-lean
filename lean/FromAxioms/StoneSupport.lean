import FromAxioms.Stone
import FromAxioms.EuclideanGap
import FromAxioms.WilsonTime
import FromAxioms.WilsonSpectrum

/-!
# Energy support and the spectrum of the generator

The generator is the full strong derivative multiplied by i. For real r,
the operator H − r has a bounded inverse into its graph exactly when r
lies outside the closed union of supports of the energy marginals.
This includes continuous spectrum and requires no bounded-energy domain
as an input. The argument works in any dimension.
-/

set_option autoImplicit false

namespace FromAxioms.StoneSupport
open Filter Set Topology MeasureTheory Stone
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (F : Flow E) (r : ℝ)

/-- Remove the oscillation at a candidate energy. -/
def rotate (t : ℝ) (x : E) : E :=
  Complex.exp (((r*t : ℝ) : ℂ) * Complex.I) • F.U t x

theorem start (x : E) : rotate F r 0 x = x := by simp [rotate,F.zero]

theorem rotate_norm (x : E) (t : ℝ) : ‖rotate F r t x‖ = ‖x‖ := by
  rw [rotate,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,LinearIsometryEquiv.norm_map]

theorem rotate_inner (x y : E) (t : ℝ) :
    ⟪rotate F r t x,y⟫_ℂ = ⟪x,rotate F r (-t) y⟫_ℂ := by
  rw [rotate,rotate,inner_smul_left,inner_smul_right,Stone.move,neg_neg]
  simp [← Complex.exp_conj]

theorem rotate_deriv (x : (generator F).domain) (t : ℝ) :
    HasDerivAt (fun s => rotate F r s x.val)
      (-Complex.I • rotate F r t (generator F x - (r : ℂ) • x.val)) t := by
  have a := (((hasDerivAt_id' t).const_mul r).ofReal_comp.mul_const Complex.I).cexp
  have b := a.smul (schrodinger F x t)
  unfold rotate
  convert b using 1 <;> try rfl
  simp only [mul_one,map_sub,map_smul]
  module

theorem rotate_bound (x : (generator F).domain) (t : ℝ) :
    ‖rotate F r t x.val - x.val‖ ≤ ‖generator F x - (r : ℂ) • x.val‖ * |t| := by
  have b := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun s => rotate F r s x.val)
    (C := ‖generator F x - (r : ℂ) • x.val‖)
    (fun s _ => (rotate_deriv F r x s).differentiableAt)
    (fun s _ => by rw [(rotate_deriv F r x s).deriv,norm_smul,norm_neg,Complex.norm_I,
      one_mul,rotate_norm]) (mem_univ 0) (mem_univ t)
  simpa only [start,sub_zero,Real.norm_eq_abs] using b

/-- An orbit estimate on an arbitrary vector can be tested against the
full derivative domain. No differentiability of the vector is required. -/
theorem test_residual (x : E) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ t, ‖rotate F r t x - x‖ ≤ K * |t|) (v : (generator F).domain) :
    ‖⟪generator F v - (r : ℂ) • v.val,x⟫_ℂ‖ ≤ ‖v.val‖ * K := by
  let f := fun t : ℝ => ⟪rotate F r t v.val,x⟫_ℂ
  have b : ‖deriv f 0‖ ≤ ‖v.val‖ * K := by
    apply norm_deriv_le_of_lip' (by positivity)
    filter_upwards with t
    dsimp only [f]
    rw [start,rotate_inner,← inner_sub_right,sub_zero,Real.norm_eq_abs,mul_assoc]
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_neg] using h (-t)) (norm_nonneg _)
  have a := ((rotate_deriv F r v 0).inner ℂ (hasDerivAt_const (0 : ℝ) x)).deriv
  unfold f at b
  rw [a,inner_zero_right,zero_add,start,inner_smul_left,norm_mul] at b
  simpa only [map_neg,Complex.conj_I,neg_neg,Complex.norm_I,one_mul] using b

theorem resolvent_excludes (h : EuclideanGap.Resolvent (generator F) r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, (∀ t, ‖rotate F r t x - x‖ ≤ δ * ‖x‖ * |t|) → x = 0 := by
  obtain ⟨R,hr,_⟩ := h
  let δ := (‖R‖ + 1)⁻¹
  have dp : 0 < δ := by unfold δ; positivity
  have dk : ‖R‖ * δ < 1 := by
    unfold δ
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  refine ⟨δ,dp,?_⟩
  intro x hx
  obtain ⟨v,ve,ge⟩ := (generator F).mem_graph_iff.mp (R x).property
  have g : generator F v - (r : ℂ) • v.val = x := by
    rw [ge,ve,sub_eq_add_neg,← neg_smul]
    exact hr x
  have b := test_residual F r x (mul_nonneg dp.le (norm_nonneg _)) hx v
  rw [g,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at b
  have norm : ‖v.val‖ ≤ ‖R‖ * ‖x‖ := by
    rw [ve]
    apply le_trans _ (R.le_opNorm x)
    rw [← Submodule.norm_coe,Prod.norm_def]
    exact le_max_left _ _
  by_contra ne
  have a := mul_le_mul_of_nonneg_right norm (mul_nonneg dp.le (norm_nonneg x))
  have c := mul_lt_mul_of_pos_right dk (sq_pos_of_pos (norm_pos_iff.mpr ne))
  linarith only [a,b,c]

variable [CompleteSpace E] {X : Type} [MeasurableSpace X] (P : WilsonSpectrum.Resolution X E)

/-- The energy marginal represents the matrix coefficient of the given
unitary time evolution, with the sign convention of Stone.generator. -/
structure Represents : Prop where
  finite : ∀ x, IsFiniteMeasure (P.diag x)
  mass : ∀ x, (P.diag x).real univ = ‖x‖^2
  matrix : ∀ x t, ⟪x,F.U t x⟫_ℂ =
    ∫ p, Complex.exp (((-(P.energy p*t) : ℝ) : ℂ) * Complex.I) ∂P.diag x

variable {F P}

theorem loss (h : Represents F P) (x : E) (t : ℝ) :
    ‖rotate F r t x - x‖^2 =
      2 * ∫ p, 1 - Real.cos (|P.energy p - r| * t) ∂P.diag x := by
  let := h.finite x
  have m := P.measurable
  have hi : Integrable
      (fun p => Complex.exp ((((r - P.energy p)*t : ℝ) : ℂ) * Complex.I)) (P.diag x) :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have a : ⟪x,rotate F r t x⟫_ℂ =
      ∫ p, Complex.exp ((((r - P.energy p)*t : ℝ) : ℂ) * Complex.I) ∂P.diag x := by
    rw [rotate,inner_smul_right,h.matrix,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have b : (⟪x,rotate F r t x⟫_ℂ).re =
      ∫ p, Real.cos ((r - P.energy p)*t) ∂P.diag x := by
    rw [a]
    simpa only [RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using (integral_re hi).symm
  have hc : Integrable (fun p => Real.cos ((r - P.energy p)*t)) (P.diag x) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have e (u : ℝ) : Real.cos (|u-r| * t) = Real.cos ((r-u)*t) := by
    rw [abs_sub_comm]
    rcases le_total 0 (r-u) with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p,neg_mul,Real.cos_neg]
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),rotate_norm,RCLike.re_to_complex,b]
  simp_rw [e]
  rw [integral_sub (integrable_const _) hc,integral_const,smul_eq_mul,h.mass]
  ring

/-- An excitation with energies in a narrow band stays close to the
corresponding pure rotation, including at arbitrarily short times. -/
theorem band_bound (h : Represents F P) (x : E) {δ : ℝ} (d : 0 ≤ δ)
    (a : ∀ᵐ p ∂P.diag x, |P.energy p - r| ≤ δ) (t : ℝ) :
    ‖rotate F r t x - x‖ ≤ δ * ‖x‖ * |t| := by
  let := h.finite x
  have m := P.measurable
  have c : Integrable (fun p => 1 - Real.cos (|P.energy p-r| * t)) (P.diag x) :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun _ => (WilsonTime.bounded _).2)
  have b : ∀ᵐ p ∂P.diag x, 1 - Real.cos (|P.energy p-r| * t) ≤ (δ*t)^2/2 := by
    filter_upwards [a] with p hp
    have u := mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) d).mpr hp) (sq_nonneg t)
    rw [mul_pow]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := |P.energy p-r| * t),
      show (|P.energy p-r| * t)^2 ≤ δ^2*t^2 by rwa [mul_pow]]
  apply le_of_sq_le_sq _ (by positivity)
  rw [loss r h]
  have k := integral_mono_ae c (integrable_const _) b
  rw [integral_const,smul_eq_mul,h.mass] at k
  rw [mul_pow,sq_abs]
  linarith only [k]

/-- Spectral mass in a set produces a nonzero vector concentrated there,
even if the set has no eigenvalues. -/
theorem band_vector (h : Represents F P) {s : Set X} (ms : MeasurableSet s)
    (x : E) (pos : 0 < P.diag x s) : ∃ y : E, y ≠ 0 ∧ ∀ᵐ p ∂P.diag y, p ∈ s := by
  let := h.finite x
  let y := P.proj s x
  have ny : y ≠ 0 := by
    intro hy
    have a := P.eval ms x
    rw [show P.proj s x = 0 from hy,inner_zero_right,Complex.ofReal_eq_zero,
      measureReal_eq_zero_iff (by finiteness)] at a
    exact pos.ne' a
  refine ⟨y,ny,?_⟩
  let := h.finite y
  have i : P.proj s y = y := by
    unfold y
    rw [← ContinuousLinearMap.comp_apply,P.mul ms ms,inter_self]
  rw [ae_iff]
  change P.diag y sᶜ = 0
  rw [← measureReal_eq_zero_iff (by finiteness),measureReal_compl ms,h.mass,sub_eq_zero]
  apply Complex.ofReal_injective
  rw [P.eval ms,i,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

/-- This uses all state laws and includes accumulation points. -/
def energySupport (P : WilsonSpectrum.Resolution X E) : Set ℝ := closure (⋃ x : E, ((P.diag x).map P.energy).support)

theorem support_ae (P : WilsonSpectrum.Resolution X E) (x : E) :
    ∀ᵐ p ∂P.diag x, P.energy p ∈ energySupport P := by
  have sub : ((P.diag x).map P.energy).support ⊆ energySupport P :=
    (subset_iUnion (fun y => ((P.diag y).map P.energy).support) x).trans subset_closure
  have z := measure_mono_null (compl_subset_compl.mpr sub) Measure.measure_compl_support
  rw [Measure.map_apply P.measurable (show IsClosed (energySupport P) from isClosed_closure).measurableSet.compl] at z
  rw [ae_iff]
  exact z

theorem support_band (h : Represents F P) (m : r ∈ energySupport P) {δ : ℝ}
    (d : 0 < δ) : ∃ y : E, y ≠ 0 ∧ ∀ᵐ p ∂P.diag y, |P.energy p - r| ≤ δ := by
  obtain ⟨e,he,ed⟩ := Metric.mem_closure_iff.mp m δ d
  obtain ⟨x,hx⟩ := mem_iUnion.mp he
  have b := (Measure.mem_support_iff_forall e).mp hx (Metric.ball r δ)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_comm])))
  rw [Measure.map_apply P.measurable measurableSet_ball] at b
  obtain ⟨y,ny,a⟩ := band_vector h (P.measurable measurableSet_ball) x b
  refine ⟨y,ny,?_⟩
  filter_upwards [a] with p hp
  have l : dist (P.energy p) r < δ := hp
  exact (Real.dist_eq _ _ ▸ l).le

theorem spectral_of_support (h : Represents F P) (m : r ∈ energySupport P) :
    (r : ℂ) ∈ EuclideanGap.spectrum (generator F) := by
  intro res
  obtain ⟨δ,d,b⟩ := resolvent_excludes F r res
  obtain ⟨y,ny,a⟩ := support_band r h m d
  exact ny (b y (band_bound r h y d.le a))

/-- Separation from the support gives a coercive estimate on the full
graph, with no upper bound on the energies of the test vector. -/
theorem away_bound (h : Represents F P) {u T : ℝ} (ht : 0 < T) (hu : 2 ≤ u*T)
    (a : ∀ e ∈ energySupport P, u < |e-r|) (x : (generator F).domain) :
    ‖x.val‖ ≤ T * ‖generator F x - (r : ℂ) • x.val‖ := by
  let K := ‖generator F x - (r : ℂ) • x.val‖
  let μ := P.diag x.val
  let := h.finite x.val
  let e := fun p => |P.energy p-r|
  have m : Measurable e := (P.measurable.sub_const _).abs
  have z : μ.real (e ⁻¹' Ioi u) = ‖x.val‖^2 := by
    rw [← h.mass]
    apply measureReal_congr
    filter_upwards [support_ae P x.val] with p hp
    exact propext ⟨fun _ => trivial, fun _ => a _ hp⟩
  have lo := WilsonTime.high (μ := μ) m ht.le hu
  rw [z] at lo
  let f := fun s : ℝ => ∫ p, 1 - Real.cos (e p * (T*s)) ∂μ
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  have k : ∀ᵐ s ∂τ, f s ≤ (K*T)^2 / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have a1 := rotate_bound F r x (T*s)
    rw [abs_of_pos (mul_pos ht hs.1)] at a1
    have a2 : ‖rotate F r (T*s) x.val - x.val‖ ≤ K*T :=
      a1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le hs.2) (norm_nonneg _))
    have v := pow_le_pow_left₀ (norm_nonneg _) a2 2
    rw [loss r h] at v
    change 2 * f s ≤ _ at v
    linarith
  have z' : (∫ s, f s ∂τ) ≤ (K*T)^2 / 2 := by
    by_cases i : Integrable f τ
    · simpa [τ] using integral_mono_ae i (integrable_const _) k
    rw [integral_undef i]
    positivity
  change ‖x.val‖^2 / 2 ≤ ∫ s, f s ∂τ at lo
  change ‖x.val‖ ≤ T*K
  rw [mul_comm]
  apply le_of_sq_le_sq _ (by unfold K; positivity)
  linarith only [lo,z']

theorem resolvent_of_off_support (h : Represents F P) (a : r ∉ energySupport P) :
    EuclideanGap.Resolvent (generator F) r := by
  have c : IsClosed (energySupport P) := isClosed_closure
  obtain ⟨δ,d,b⟩ := Metric.mem_nhds_iff.mp (c.isOpen_compl.mem_nhds a)
  have sep (e : ℝ) (he : e ∈ energySupport P) : δ/2 < |e-r| := by
    have k : δ ≤ dist e r := le_of_not_gt fun lt => b (Metric.mem_ball.mpr lt) he
    rw [Real.dist_eq] at k
    linarith
  have ht : 0 < 4/δ := by positivity
  have hu : 2 ≤ (δ/2)*(4/δ) := by field_simp; linarith
  apply EuclideanGap.invert (self_adjoint F) ht.le
  intro x y m
  obtain ⟨v,vx,vy⟩ := (generator F).mem_graph_iff.mp m
  change v.val = x at vx
  change generator F v = y at vy
  rw [← vx,← vy]
  exact away_bound r h ht hu sep v

/-- The real part of the unbounded-operator spectrum is exactly the closed
union of the supports of the energy laws of individual vectors. -/
theorem spectrum_eq (h : Represents F P) :
    {a : ℝ | (a : ℂ) ∈ EuclideanGap.spectrum (generator F)} = energySupport P := by
  ext a
  exact ⟨fun m => of_not_not fun z => m (resolvent_of_off_support a h z),
    spectral_of_support a h⟩

end
end FromAxioms.StoneSupport
