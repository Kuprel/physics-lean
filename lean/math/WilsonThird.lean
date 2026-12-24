import math.WilsonFrobenius

/-!
# A third copy

Let the weight W(p,q) of two copies of a variable be a mixture of products,

  W(p,q) = ∫ φ_z(p) φ_z(q) dz      with φ_z ≥ 0.

Given z the two copies are independent with the same law. Let r be a third one. If a function F of
two copies satisfies F(p,q) ≤ H(y,p) + H(y,q) for every y, one can choose for y a function of z and
of the third copy. So the mean of F is at most twice the mean of H(y(z,q),p) (`mixture`).

The exponential of a sum of squares K is such a mixture (`squares_mix`). So is a Gaussian weight:
z is a point of the space, and 2z - q is then the point p with independent Gaussian noise
(`bell_reflect`).
-/

set_option autoImplicit false

namespace Theory.WilsonThird
open MeasureTheory ProbabilityTheory Function Theory.WilsonTransfer
open scoped ENNReal InnerProductSpace
noncomputable section

/-! ## The third copy -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- Two independent copies with the density φ are compared with a third one. -/
theorem copy {φ : X → ℝ≥0∞} (mφ : Measurable φ) (fin : ∫⁻ p, φ p ∂μ ≠ ∞) {F H : X → X → ℝ≥0∞}
    (mH : Measurable (uncurry H)) (h : ∀ r p q, F p q ≤ H r p + H r q) :
    ∫⁻ p, ∫⁻ q, φ p * φ q * F q p ∂μ ∂μ ≤ 2 * ∫⁻ p, ∫⁻ q, φ p * φ q * H q p ∂μ ∂μ := by
  set S := ∫⁻ p, φ p ∂μ with hS
  rcases eq_or_ne S 0 with z | z
  · have a : φ =ᵐ[μ] 0 := (lintegral_eq_zero_iff mφ).mp z
    have b : ∫⁻ p, ∫⁻ q, φ p * φ q * F q p ∂μ ∂μ = 0 := by
      refine (lintegral_congr_ae (a.mono fun p hp => ?_)).trans lintegral_zero
      simp only [hp,Pi.zero_apply,zero_mul,lintegral_zero]
    rw [b]
    exact zero_le
  have mh (r : X) : Measurable (H r) := mH.comp measurable_prodMk_left
  have mφh (r : X) : Measurable fun p => φ p * H r p := mφ.mul (mh r)
  let J (r : X) : ℝ≥0∞ := ∫⁻ p, φ p * H r p ∂μ
  have mJ : Measurable J := Measurable.lintegral_prod_right (f := fun r p => φ p * H r p)
    ((mφ.comp measurable_snd).mul mH)
  have one (r : X) : ∫⁻ p, ∫⁻ q, φ p * φ q * F q p ∂μ ∂μ ≤ 2 * S * J r := by
    calc ∫⁻ p, ∫⁻ q, φ p * φ q * F q p ∂μ ∂μ
        ≤ ∫⁻ p, ∫⁻ q, (φ p * (φ q * H r q) + φ q * (φ p * H r p)) ∂μ ∂μ := by
          refine lintegral_mono fun p => lintegral_mono fun q => ?_
          refine (mul_le_mul_right (h r q p) _).trans_eq ?_
          ring
      _ = ∫⁻ p, (φ p * J r + S * (φ p * H r p)) ∂μ := by
          refine lintegral_congr fun p => ?_
          rw [lintegral_add_left ((mφh r).const_mul _),lintegral_const_mul _ (mφh r),
            lintegral_mul_const _ mφ]
      _ = S * J r + S * J r := by
          rw [lintegral_add_left (mφ.mul_const _),lintegral_mul_const _ mφ,
            lintegral_const_mul _ (mφh r)]
      _ = _ := by ring
  have all : S * ∫⁻ p, ∫⁻ q, φ p * φ q * F q p ∂μ ∂μ ≤ S * (2 * ∫⁻ r, φ r * J r ∂μ) := by
    calc S * ∫⁻ p, ∫⁻ q, φ p * φ q * F q p ∂μ ∂μ
        = ∫⁻ r, φ r * ∫⁻ p, ∫⁻ q, φ p * φ q * F q p ∂μ ∂μ ∂μ := (lintegral_mul_const _ mφ).symm
      _ ≤ ∫⁻ r, φ r * (2 * S * J r) ∂μ := lintegral_mono fun r => mul_le_mul_right (one r) _
      _ = ∫⁻ r, 2 * S * (φ r * J r) ∂μ := lintegral_congr fun r => mul_left_comm _ _ _
      _ = _ := by
        have m : Measurable fun r => φ r * J r := mφ.mul mJ
        rw [lintegral_const_mul _ m]
        ring
  refine ((ENNReal.mul_le_mul_iff_right z fin).mp all).trans_eq ?_
  congr 1
  have m : Measurable (uncurry fun r p => φ r * (φ p * H r p)) :=
    (mφ.comp measurable_fst).mul ((mφ.comp measurable_snd).mul mH)
  calc ∫⁻ r, φ r * J r ∂μ = ∫⁻ r, ∫⁻ p, φ r * (φ p * H r p) ∂μ ∂μ :=
        lintegral_congr fun r => (lintegral_const_mul _ (mφh r)).symm
    _ = ∫⁻ p, ∫⁻ r, φ r * (φ p * H r p) ∂μ ∂μ := lintegral_lintegral_swap m.aemeasurable
    _ = _ := lintegral_congr fun p => lintegral_congr fun r => by ring

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y] {ζ : Measure Z} [SFinite ζ]

/-- The order of three integrations. -/
theorem swap_three {f : Z → X → X → ℝ≥0∞} (m : Measurable fun t : Z × X × X => f t.1 t.2.1 t.2.2) :
    ∫⁻ p, ∫⁻ q, ∫⁻ z, f z p q ∂ζ ∂μ ∂μ = ∫⁻ z, ∫⁻ p, ∫⁻ q, f z p q ∂μ ∂μ ∂ζ := by
  have a (p : X) : ∫⁻ q, ∫⁻ z, f z p q ∂ζ ∂μ = ∫⁻ z, ∫⁻ q, f z p q ∂μ ∂ζ :=
    lintegral_lintegral_swap (f := fun q z => f z p q) (m.comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable
  rw [lintegral_congr a]
  refine lintegral_lintegral_swap (f := fun p z => ∫⁻ q, f z p q ∂μ) ?_
  exact (Measurable.lintegral_prod_right' (f := fun t : (X × Z) × X => f t.1.2 t.1.1 t.2) (m.comp
    ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).aemeasurable

/-- **The third copy for a mixture of products.** -/
theorem mixture {φ : Z → X → ℝ≥0∞} (mφ : Measurable (uncurry φ)) {r : Z → X → Y}
    (mr : Measurable (uncurry r)) {F : X → X → ℝ≥0∞} (mF : Measurable (uncurry F))
    {H : Y → X → ℝ≥0∞} (mH : Measurable (uncurry H)) (h : ∀ y p q, F p q ≤ H y p + H y q)
    {W : X → X → ℝ≥0∞} (hW : ∀ p q, ∫⁻ z, φ z p * φ z q ∂ζ = W p q)
    (fin : ∫⁻ p, ∫⁻ q, W p q ∂μ ∂μ ≠ ∞) {T : X → ℝ≥0∞}
    (hT : ∀ p q, ∫⁻ z, φ z p * φ z q * H (r z q) p ∂ζ = W p q * T p) :
    ∫⁻ p, ∫⁻ q, W p q * F q p ∂μ ∂μ ≤ 2 * ∫⁻ p, ∫⁻ q, W p q * T p ∂μ ∂μ := by
  have mz (z : Z) : Measurable (φ z) := mφ.comp measurable_prodMk_left
  have m1 : Measurable fun t : Z × X × X => φ t.1 t.2.1 :=
    mφ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have m2 : Measurable fun t : Z × X × X => φ t.1 t.2.2 :=
    mφ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have m3 : Measurable fun t : Z × X × X => F t.2.2 t.2.1 :=
    mF.comp ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have m4 : Measurable fun t : Z × X × X => H (r t.1 t.2.2) t.2.1 :=
    mH.comp ((mr.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd))
  -- almost every density has a finite integral
  have ok : ∀ᵐ z ∂ζ, ∫⁻ p, φ z p ∂μ ≠ ∞ := by
    have e : ∫⁻ p, ∫⁻ q, W p q ∂μ ∂μ = ∫⁻ z, (∫⁻ p, φ z p ∂μ) * ∫⁻ p, φ z p ∂μ ∂ζ := by
      simp only [← hW]
      rw [swap_three (f := fun z p q => φ z p * φ z q) (m1.mul m2)]
      refine lintegral_congr fun z => ?_
      rw [← lintegral_mul_const _ (mz z)]
      exact lintegral_congr fun p => lintegral_const_mul _ (mz z)
    rw [e] at fin
    have mS : Measurable fun z => ∫⁻ p, φ z p ∂μ := Measurable.lintegral_prod_right mφ
    have m : Measurable fun z => (∫⁻ p, φ z p ∂μ) * ∫⁻ p, φ z p ∂μ := mS.mul mS
    filter_upwards [ae_lt_top m fin] with z hz q
    rw [q] at hz
    exact absurd hz (by simp)
  calc ∫⁻ p, ∫⁻ q, W p q * F q p ∂μ ∂μ
      = ∫⁻ p, ∫⁻ q, ∫⁻ z, φ z p * φ z q * F q p ∂ζ ∂μ ∂μ := by
        refine lintegral_congr fun p => lintegral_congr fun q => ?_
        rw [← hW,lintegral_mul_const]
        exact (mφ.comp measurable_prodMk_right).mul (mφ.comp measurable_prodMk_right)
    _ = ∫⁻ z, ∫⁻ p, ∫⁻ q, φ z p * φ z q * F q p ∂μ ∂μ ∂ζ :=
        swap_three (f := fun z p q => φ z p * φ z q * F q p) ((m1.mul m2).mul m3)
    _ ≤ ∫⁻ z, 2 * ∫⁻ p, ∫⁻ q, φ z p * φ z q * H (r z q) p ∂μ ∂μ ∂ζ := by
        refine lintegral_mono_ae (ok.mono fun z hz => ?_)
        exact copy (H := fun q p => H (r z q) p) (mz z) hz
          (mH.comp (((mr.comp measurable_prodMk_left).comp measurable_fst).prodMk measurable_snd))
          fun s p q => h (r z s) p q
    _ = 2 * ∫⁻ p, ∫⁻ q, ∫⁻ z, φ z p * φ z q * H (r z q) p ∂ζ ∂μ ∂μ := by
        rw [swap_three (f := fun z p q => φ z p * φ z q * H (r z q) p) ((m1.mul m2).mul m4),
          lintegral_const_mul' _ _ (by simp)]
    _ = _ := by simp only [hT]

end

/-! ## Sums of squares -/

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {K : X → X → ℝ}

/-- The exponential of a product as a mean over a standard Gaussian variable. -/
theorem exp_mix (s t : ℝ) : ∫⁻ z, ENNReal.ofReal (Real.exp (s * z - s^2/2)) *
    ENNReal.ofReal (Real.exp (t * z - t^2/2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.exp (s * t)) := by
  have e (z : ℝ) : ENNReal.ofReal (Real.exp (s * z - s^2/2)) *
      ENNReal.ofReal (Real.exp (t * z - t^2/2)) =
        ENNReal.ofReal (Real.exp (-(s^2+t^2)/2) * Real.exp ((s+t) * z)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_mul_gaussianReal _).const_mul _)
    (Filter.Eventually.of_forall fun z => by positivity),integral_const_mul]
  have m := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (s+t)
  simp only [mgf] at m
  rw [m,← Real.exp_add]
  congr 2
  push_cast
  ring

/-- **The exponential of a sum of squares is a mixture of products.** -/
theorem squares_mix (h : Squares K) : ∃ (Z : Type) (_ : MeasurableSpace Z) (ζ : Measure Z)
    (_ : SFinite ζ) (ψ : Z → X → ℝ≥0∞), Measurable (uncurry ψ) ∧
      ∀ p q, ∫⁻ z, ψ z p * ψ z q ∂ζ = ENNReal.ofReal (Real.exp (K p q)) := by
  induction h with
  | basic f c =>
    refine ⟨ℝ,inferInstance,gaussianReal 0 1,inferInstance,
      fun z p => ENNReal.ofReal (Real.exp (f p * z - f p^2/2)),?_,fun p q => exp_mix _ _⟩
    have m := c.measurable
    simp only [uncurry_def]
    fun_prop
  | add _ _ ih ik =>
    obtain ⟨Z,_,ζ,_,ψ,m,e⟩ := ih
    obtain ⟨Z',_,ζ',_,ψ',m',e'⟩ := ik
    refine ⟨Z × Z',inferInstance,ζ.prod ζ',inferInstance,fun z p => ψ z.1 p * ψ' z.2 p,?_,
      fun p q => ?_⟩
    · exact (m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (m'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    · have mz (p : X) : Measurable fun z => ψ z p := m.comp measurable_prodMk_right
      have mz' (p : X) : Measurable fun z => ψ' z p := m'.comp measurable_prodMk_right
      rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,← e,← e',
        ← lintegral_prod_mul (f := fun z => ψ z p * ψ z q) (g := fun z => ψ' z p * ψ' z q)
          ((mz p).mul (mz q)).aemeasurable ((mz' p).mul (mz' q)).aemeasurable]
      exact lintegral_congr fun z => mul_mul_mul_comm _ _ _ _

end

/-! ## Products of densities -/

section
variable {V : Type} [MeasurableSpace V]

theorem prod_fin {n : ℕ} {f : Fin n → V → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (ν : Fin n → Measure V) [∀ i, SigmaFinite (ν i)] :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν = ∏ i, ∫⁻ x, f i x ∂ν i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),Fin.prod_univ_succ,
      ← ih (fun i => hf _) (fun i => ν i.succ),← lintegral_prod_mul (hf 0).aemeasurable
        (Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Fin.prod_univ_succ]
    rfl

variable {ι : Type} [Fintype ι]

/-- The integral of a product of functions of one variable each. -/
theorem prod_pi {f : ι → V → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (ν : ι → Measure V)
    [∀ i, SigmaFinite (ν i)] : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν = ∏ i, ∫⁻ x, f i x ∂ν i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft ν e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _),← e.prod_comp fun i => ∫⁻ x, f i x ∂ν i,
    ← prod_fin (fun i => hf (e i)) fun i => ν (e i)]
  refine lintegral_congr fun x => ?_
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]

/-- A product of measures with densities has the product of the densities as density. -/
theorem pi_density (ν : Measure V) [SigmaFinite ν] {f : V → ℝ≥0∞} (hf : Measurable f)
    [SigmaFinite (ν.withDensity f)] : Measure.pi (fun _ : ι => ν.withDensity f) =
      (Measure.pi fun _ : ι => ν).withDensity fun x => ∏ i, f (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi,
    prod_pi fun _ => hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

end

/-! ## Gaussian weights -/

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A Gaussian weight without normalization. -/
def bell (c : ℝ) (v : V) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c * ‖v‖^2))

/-- The product of two weights with the same center. -/
theorem bell_center (b : ℝ) (s t n : V) :
    bell (2*b) (s - (n + (1/2 : ℝ) • (s+t))) * bell (2*b) (t - (n + (1/2 : ℝ) • (s+t))) =
      bell b (s-t) * bell (4*b) n := by
  have s1 : s - (n + (1/2 : ℝ) • (s+t)) = (1/2 : ℝ) • (s-t) - n := by module
  have s2 : t - (n + (1/2 : ℝ) • (s+t)) = -((1/2 : ℝ) • (s-t) + n) := by module
  unfold bell
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add,s1,s2,norm_neg,norm_sub_sq_real,norm_add_sq_real,norm_smul]
  congr 2
  norm_num
  ring

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

omit [InnerProductSpace ℝ V] [SecondCountableTopology V] in
theorem bell_meas (c : ℝ) : Measurable (bell (V := V) c) := by
  unfold bell
  fun_prop

variable {ι : Type} [Fintype ι]

omit [SecondCountableTopology V] in
/-- **The third copy for a Gaussian weight.** The point z is the common center of the variables
near s and t. The reflection 2z - t of t is s with Gaussian noise. -/
theorem bell_reflect (ν : Measure V) [SigmaFinite ν] [ν.IsAddRightInvariant] (b : ℝ)
    [SigmaFinite (ν.withDensity (bell (4*b)))] (s t : ι → V) {h : (ι → V) → ℝ≥0∞}
    (mh : Measurable h) :
    ∫⁻ z, (∏ i, bell (2*b) (s i - z i)) * (∏ i, bell (2*b) (t i - z i)) * h ((2:ℝ) • z - t)
      ∂Measure.pi (fun _ => ν) = (∏ i, bell b (s i - t i)) *
        ∫⁻ n, h (s + (2:ℝ) • n) ∂Measure.pi (fun _ => ν.withDensity (bell (4*b))) := by
  rw [← lintegral_add_right_eq_self _ ((1/2 : ℝ) • (s+t))]
  have e (z : ι → V) : (∏ i, bell (2*b) (s i - (z + (1/2 : ℝ) • (s+t)) i)) *
      (∏ i, bell (2*b) (t i - (z + (1/2 : ℝ) • (s+t)) i)) *
        h ((2:ℝ) • (z + (1/2 : ℝ) • (s+t)) - t) = (∏ i, bell b (s i - t i)) *
          ((∏ i, bell (4*b) (z i)) * h (s + (2:ℝ) • z)) := by
    have k : (2:ℝ) • (z + (1/2 : ℝ) • (s+t)) - t = s + (2:ℝ) • z := by module
    rw [k,← mul_assoc,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => bell_center b (s i) (t i) (z i)
  have m1 : Measurable fun z : ι → V => ∏ i, bell (4*b) (z i) :=
    Finset.measurable_prod _ fun i _ => (bell_meas _).comp (measurable_pi_apply i)
  have m2 : Measurable fun z : ι → V => h (s + (2:ℝ) • z) := mh.comp (by fun_prop)
  have m3 : Measurable fun z : ι → V => (∏ i, bell (4*b) (z i)) * h (s + (2:ℝ) • z) := m1.mul m2
  simp only [e]
  rw [lintegral_const_mul _ m3,pi_density ν (bell_meas _),
    lintegral_withDensity_eq_lintegral_mul _ m1 m2]
  rfl

end

end
end Theory.WilsonThird
