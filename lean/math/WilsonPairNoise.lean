import math.WilsonGaussLaw

/-!
# Two coupled copies and independent noise

Let p and q be two copies of a variable with the joint weight

  w(p) w(q) exp(K(p,q)) exp(-b ∑ ‖u(p)_i - u(q)_i‖²),

where K is a sum of squares and the u(p)_i are unitary matrices. Let F and H be nonnegative
functions of two families of unitary matrices with F(s,t) ≤ H(r,s) + H(r,t). Then the mean of
F(u(q),u(p)) is at most twice the mean of H(u(q) g,u(q)), where the g_i are independent random
unitary matrices with the law `kick (4b)` (`pair_bound`).
-/

set_option autoImplicit false

namespace Theory.WilsonPairNoise
open MeasureTheory Function Theory.WilsonThird Theory.WilsonPolar Theory.WilsonCayley
open Theory.WilsonGaussLaw Theory.WilsonTransfer Theory.WilsonFrobenius
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable {N ι : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype ι]

/-- The third copy for unitary matrices. The point z is close to s and to t. The nearest unitary
matrix to 2z - t is s with independent noise. -/
theorem kick_reflect {b : ℝ} (hb : 0 < b) (s t : ι → Uni N) {h : (ι → Uni N) → ℝ≥0∞}
    (mh : Measurable h) :
    ∫⁻ z, (∏ i, bell (2*b) ((s i : Matrix N N ℂ) - z i)) *
      (∏ i, bell (2*b) ((t i : Matrix N N ℂ) - z i)) *
        h (fun i => near ((2:ℝ) • z i - (t i : Matrix N N ℂ)))
          ∂Measure.pi (fun _ => flat (Matrix N N ℂ) (4*b)) =
      (∏ i, bell b ((s i : Matrix N N ℂ) - t i)) *
        ∫⁻ g, h (s * g) ∂Measure.pi (fun _ => kick N (4*b)) := by
  have hb4 : 0 < 4*b := by positivity
  have := flat_finite (V := Matrix N N ℂ) hb4
  have := flat_shift (V := Matrix N N ℂ) hb4
  have := gauss_prob (V := Matrix N N ℂ) hb4
  have : IsProbabilityMeasure ((flat (Matrix N N ℂ) (4*b)).withDensity (bell (4*b))) := this
  rw [← kick_shift hb4 s mh]
  exact bell_reflect (flat (Matrix N N ℂ) (4*b)) b (fun i => (s i : Matrix N N ℂ))
    (fun i => (t i : Matrix N N ℂ)) (h := fun y => h fun i => near (y i))
    (mh.comp (measurable_pi_lambda _ fun i => near_meas.comp (measurable_pi_apply i)))

end

/-! ## The joint weight -/

theorem sub_two (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : MeasurableSub₂ V := by infer_instance

scoped instance matSub {N : Type} [Fintype N] [DecidableEq N] : MeasurableSub₂ (Matrix N N ℂ) :=
  sub_two (Matrix N N ℂ)

section
variable {X : Type} {N ι : Type} [Fintype N] [DecidableEq N] [Fintype ι]

/-- The weight of two copies. -/
def joint (b : ℝ) (w : X → ℝ) (K : X → X → ℝ) (u : X → ι → Uni N) (p : X × X) : ℝ :=
  w p.1 * w p.2 * Real.exp (K p.1 p.2) *
    Real.exp (-b * ∑ i, ‖(u p.1 i : Matrix N N ℂ) - u p.2 i‖^2)

variable {b : ℝ} {w : X → ℝ} {K : X → X → ℝ} {u : X → ι → Uni N}

theorem joint_nonneg (w0 : ∀ x, 0 ≤ w x) (p : X × X) : 0 ≤ joint b w K u p :=
  mul_nonneg (mul_nonneg (mul_nonneg (w0 _) (w0 _)) (Real.exp_pos _).le) (Real.exp_pos _).le

theorem joint_split (w0 : ∀ x, 0 ≤ w x) (p q : X) : ENNReal.ofReal (joint b w K u (p,q)) =
    ENNReal.ofReal (w p) * ENNReal.ofReal (w q) * ENNReal.ofReal (Real.exp (K p q)) *
      ∏ i, bell b ((u p i : Matrix N N ℂ) - u q i) := by
  unfold joint bell
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (w0 _) (w0 _)) (Real.exp_pos _).le),
    ENNReal.ofReal_mul (mul_nonneg (w0 _) (w0 _)),ENNReal.ofReal_mul (w0 _),Finset.mul_sum,
    Real.exp_sum,ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]

variable [TopologicalSpace X]

theorem joint_symm (hK : Squares K) (p q : X) : joint b w K u (p,q) = joint b w K u (q,p) := by
  unfold joint
  dsimp only
  rw [hK.symmetric p q,mul_comm (w p)]
  simp only [norm_sub_rev]

omit [Fintype ι] in
theorem entry_cont (cu : Continuous u) (i : ι) : Continuous fun x => (u x i : Matrix N N ℂ) :=
  continuous_subtype_val.comp ((continuous_apply i).comp cu)

theorem joint_cont (cw : Continuous w) (hK : Squares K) (cu : Continuous u) :
    Continuous (joint b w K u) := by
  have cK := hK.cont
  have c := entry_cont cu
  unfold joint
  fun_prop

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty N]

omit [SecondCountableTopology X] in
/-- The joint weight is a mixture of products. The reflection of the second copy at the mixing
variable is the first copy with independent noise. -/
theorem joint_mix (hb : 0 < b) (cw : Continuous w) (w0 : ∀ x, 0 ≤ w x) (hK : Squares K)
    (cu : Continuous u) : ∃ (Z : Type) (_ : MeasurableSpace Z) (ζ : Measure Z) (_ : SFinite ζ)
      (φ : Z → X → ℝ≥0∞) (r : Z → X → ι → Uni N), Measurable (uncurry φ) ∧ Measurable (uncurry r) ∧
        ∀ p q, ∀ h : (ι → Uni N) → ℝ≥0∞, Measurable h →
          ∫⁻ z, φ z p * φ z q * h (r z q) ∂ζ = ENNReal.ofReal (joint b w K u (p,q)) *
            ∫⁻ g, h (u p * g) ∂Measure.pi (fun _ => kick N (4*b)) := by
  obtain ⟨Z,_,ζ,_,ψ,mψ,e⟩ := squares_mix hK
  have := flat_finite (V := Matrix N N ℂ) (show 0 < 4*b by positivity)
  have mu (i : ι) : Measurable fun x => (u x i : Matrix N N ℂ) := (entry_cont cu i).measurable
  have mz (i : ι) : Measurable fun t : (Z × (ι → Matrix N N ℂ)) × X => t.1.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have mx (i : ι) : Measurable fun t : (Z × (ι → Matrix N N ℂ)) × X => (u t.2 i : Matrix N N ℂ) :=
    (mu i).comp measurable_snd
  have mB (p : X) : Measurable fun z : ι → Matrix N N ℂ =>
      ∏ i, bell (2*b) ((u p i : Matrix N N ℂ) - z i) :=
    Finset.measurable_prod _ fun i _ => (bell_meas _).comp
      (measurable_const.sub (measurable_pi_apply i))
  refine ⟨Z × (ι → Matrix N N ℂ),inferInstance,
    ζ.prod (Measure.pi fun _ => flat (Matrix N N ℂ) (4*b)),inferInstance,
    fun z p => ENNReal.ofReal (w p) * ψ z.1 p * ∏ i, bell (2*b) ((u p i : Matrix N N ℂ) - z.2 i),
    fun z q i => near ((2:ℝ) • z.2 i - (u q i : Matrix N N ℂ)),?_,?_,fun p q h mh => ?_⟩
  · refine ((cw.measurable.ennreal_ofReal.comp measurable_snd).mul (mψ.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul ?_
    exact Finset.measurable_prod _ fun i _ => (bell_meas _).comp ((mx i).sub (mz i))
  · exact measurable_pi_lambda _ fun i => near_meas.comp (((mz i).const_smul (2:ℝ)).sub (mx i))
  have m1 : Measurable fun z => ψ z p * ψ z q :=
    (mψ.comp measurable_prodMk_right).mul (mψ.comp measurable_prodMk_right)
  have m2 : Measurable fun z : ι → Matrix N N ℂ =>
      (∏ i, bell (2*b) ((u p i : Matrix N N ℂ) - z i)) *
        (∏ i, bell (2*b) ((u q i : Matrix N N ℂ) - z i)) *
          h (fun i => near ((2:ℝ) • z i - (u q i : Matrix N N ℂ))) :=
    ((mB p).mul (mB q)).mul (mh.comp (measurable_pi_lambda _ fun i => near_meas.comp
      (((measurable_pi_apply i).const_smul (2:ℝ)).sub measurable_const)))
  have k (z : Z × (ι → Matrix N N ℂ)) :
      ENNReal.ofReal (w p) * ψ z.1 p * (∏ i, bell (2*b) ((u p i : Matrix N N ℂ) - z.2 i)) *
        (ENNReal.ofReal (w q) * ψ z.1 q * ∏ i, bell (2*b) ((u q i : Matrix N N ℂ) - z.2 i)) *
          h (fun i => near ((2:ℝ) • z.2 i - (u q i : Matrix N N ℂ))) =
      ENNReal.ofReal (w p) * ENNReal.ofReal (w q) * ((ψ z.1 p * ψ z.1 q) *
        ((∏ i, bell (2*b) ((u p i : Matrix N N ℂ) - z.2 i)) *
          (∏ i, bell (2*b) ((u q i : Matrix N N ℂ) - z.2 i)) *
            h (fun i => near ((2:ℝ) • z.2 i - (u q i : Matrix N N ℂ))))) := by ring
  simp only [k]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    lintegral_prod_mul m1.aemeasurable m2.aemeasurable,e,kick_reflect hb (u p) (u q) mh,
    joint_split w0]
  ring

end

/-! ## The comparison -/

scoped instance uniSecond {N : Type} [Fintype N] [DecidableEq N] :
    SecondCountableTopology (Uni N) := by
  have : SecondCountableTopology (Matrix N N ℂ) :=
    inferInstanceAs (SecondCountableTopology (N → N → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {N ι : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype ι]
  {b : ℝ} {w : X → ℝ} {K : X → X → ℝ} {u : X → ι → Uni N}

/-- The mean over the noise is a continuous function. -/
theorem noise_cont (c : ℝ) (hc : 0 < c) {Y : Type} [TopologicalSpace Y] {v : Y → ι → Uni N}
    (cv : Continuous v) {H : (ι → Uni N) → (ι → Uni N) → ℝ} (cH : Continuous (uncurry H)) :
    Continuous fun x => ∫ g, H (v x * g) (v x) ∂Measure.pi (fun _ => kick N c) := by
  have := kick_prob (N := N) hc
  have a : Continuous (uncurry fun (s g : ι → Uni N) => H (s * g) s) :=
    cH.comp ((continuous_fst.mul continuous_snd).prodMk continuous_fst)
  exact (average_cont (Measure.pi fun _ : ι => kick N c) a).comp cv

/-- **Two coupled copies are not farther apart than independent noise.** -/
theorem pair_bound (μ : Measure X) [IsFiniteMeasure μ] (hb : 0 < b) (cw : Continuous w)
    (w0 : ∀ x, 0 ≤ w x) (hK : Squares K) (cu : Continuous u)
    {F H : (ι → Uni N) → (ι → Uni N) → ℝ} (cF : Continuous (uncurry F))
    (cH : Continuous (uncurry H)) (F0 : ∀ s t, 0 ≤ F s t) (H0 : ∀ s t, 0 ≤ H s t)
    (h : ∀ r s t, F s t ≤ H r s + H r t) :
    ∫ p, joint b w K u p * F (u p.2) (u p.1) ∂μ.prod μ ≤ 2 * ∫ p, joint b w K u p *
      ∫ g, H (u p.2 * g) (u p.2) ∂Measure.pi (fun _ => kick N (4*b)) ∂μ.prod μ := by
  have hb4 : 0 < 4*b := by positivity
  have := kick_prob (N := N) hb4
  let T (x : X) : ℝ := ∫ g, H (u x * g) (u x) ∂Measure.pi (fun _ => kick N (4*b))
  have cT : Continuous T := noise_cont _ hb4 cu cH
  have T0 (x : X) : 0 ≤ T x := integral_nonneg fun g => H0 _ _
  have cJ : Continuous (joint b w K u) := joint_cont cw hK cu
  have J0 : ∀ p, 0 ≤ joint b w K u p := joint_nonneg w0
  obtain ⟨Z,_,ζ,_,φ,r,mφ,mr,key⟩ := joint_mix hb cw w0 hK cu
  have cF' : Continuous fun p : X × X => F (u p.1) (u p.2) :=
    cF.comp ((cu.comp continuous_fst).prodMk (cu.comp continuous_snd))
  have cH' : Continuous fun p : (ι → Uni N) × X => H p.1 (u p.2) :=
    cH.comp (continuous_fst.prodMk (cu.comp continuous_snd))
  have eT (x : X) : ∫⁻ g, ENNReal.ofReal (H (u x * g) (u x)) ∂Measure.pi (fun _ => kick N (4*b)) =
      ENNReal.ofReal (T x) := by
    refine (ofReal_integral_eq_lintegral_ofReal (WilsonField.cont_int _ ?_)
      (Filter.Eventually.of_forall fun g => H0 _ _)).symm
    exact cH.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  have real {f : X × X → ℝ} (cf : Continuous f) (f0 : ∀ p, 0 ≤ f p) :
      ENNReal.ofReal (∫ p, f p ∂μ.prod μ) = ∫⁻ p, ∫⁻ q, ENNReal.ofReal (f (p,q)) ∂μ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (WilsonField.cont_int _ cf)
      (Filter.Eventually.of_forall f0),lintegral_prod _ cf.measurable.ennreal_ofReal.aemeasurable]
  have flip : ∫ p, joint b w K u p * T p.2 ∂μ.prod μ = ∫ p, joint b w K u p * T p.1 ∂μ.prod μ := by
    rw [← integral_prod_swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change joint b w K u (p.2,p.1) * T p.1 = joint b w K u (p.1,p.2) * T p.1
    rw [joint_symm hK]
  have m := mixture (μ := μ) (ζ := ζ) mφ mr
    (F := fun p q => ENNReal.ofReal (F (u p) (u q))) (H := fun y p => ENNReal.ofReal (H y (u p)))
    (W := fun p q => ENNReal.ofReal (joint b w K u (p,q))) (T := fun p => ENNReal.ofReal (T p))
    cF'.measurable.ennreal_ofReal cH'.measurable.ennreal_ofReal
    (fun y p q => by
      rw [← ENNReal.ofReal_add (H0 _ _) (H0 _ _)]
      exact ENNReal.ofReal_le_ofReal (h _ _ _))
    (fun p q => by simpa using key p q (fun _ => 1) measurable_const)
    (by
      rw [← real cJ J0]
      exact ENNReal.ofReal_ne_top)
    (fun p q => by
      rw [← eT]
      exact key p q (fun y => ENNReal.ofReal (H y (u p)))
        (cH'.comp (Continuous.prodMk_left p)).measurable.ennreal_ofReal)
  change _ ≤ 2 * ∫ p, joint b w K u p * T p.2 ∂μ.prod μ
  rw [flip]
  have B0 : 0 ≤ 2 * ∫ p, joint b w K u p * T p.1 ∂μ.prod μ :=
    mul_nonneg zero_le_two (integral_nonneg fun p => mul_nonneg (J0 p) (T0 _))
  refine (ENNReal.ofReal_le_ofReal_iff B0).mp ?_
  rw [ENNReal.ofReal_mul zero_le_two,
    real (f := fun p => joint b w K u p * F (u p.2) (u p.1)) (cJ.mul (cF'.comp continuous_swap))
      fun p => mul_nonneg (J0 p) (F0 _ _),
    real (f := fun p => joint b w K u p * T p.1) (cJ.mul (cT.comp continuous_fst))
      fun p => mul_nonneg (J0 p) (T0 _)]
  simp only [ENNReal.ofReal_mul (J0 _)]
  refine m.trans_eq ?_
  rw [ENNReal.ofReal_ofNat]

end

end
end Theory.WilsonPairNoise
