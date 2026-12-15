import FromAxioms.ShellDensity

/-!
# Regular packets on an arbitrary mass orbit

For a vector with bounded spectral density, average its Lorentz translates
against a compactly supported continuous function. The result is continuous
under frame changes uniformly in the size of the momentum window, after
normalizing by the square root of its invariant measure.
-/

namespace FromAxioms.RegularPacket
open MeasureTheory Filter Topology Wigner SpinFrame SpinPoincare
open SharpMass ShellDensity MomentumProjection HaarOrbit
open scoped ENNReal Pointwise
noncomputable section

abbrev K := C(Spinor, ℝ)

def shift (A : Spinor) (f : K) : K := ⟨fun B => f (A⁻¹ * B),by fun_prop⟩

theorem shifted (A : Spinor) {f : K} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(shift A f)) := hf.comp_homeomorph (Homeomorph.mulLeft A⁻¹)

theorem difference {f : K} (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun A => ∫ B, ‖shift A f B - f B‖ ∂haar) (𝓝 1) (𝓝 0) := by
  obtain ⟨t,tc,ht⟩ := exists_compact_mem_nhds (1 : Spinor)
  have kc : IsCompact (tsupport f) := hf
  have c : ContinuousOn (fun A => ∫ B, ‖shift A f B - f B‖ ∂haar) t := by
    apply continuousOn_integral_of_compact_support ((tc.smul_set kc).union kc)
    · exact (((f.continuous.comp (continuous_fst.inv.mul continuous_snd)).sub
        (f.continuous.comp continuous_snd)).norm).continuousOn
    · intro A B hA out
      have a : f B = 0 := by
        by_contra n
        exact out (Or.inr (subset_tsupport f n))
      have b : f (A⁻¹ * B) = 0 := by
        by_contra n
        exact out (Or.inl ⟨A,hA,A⁻¹ * B,subset_tsupport f n,mul_inv_cancel_left _ _⟩)
      simp [shift,a,b]
  simpa [ContinuousAt,shift] using c.continuousAt ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} (O : Orbit h)

def R (U : SharpMass.Action H) (A : Spinor) := U (Imprimitivity.frame A)

omit [CompleteSpace H] in
theorem R_one (x : H) : R U 1 x = x := by
  change U 1 x = _
  rw [map_one]
  rfl

omit [CompleteSpace H] in
theorem R_mul (A B : Spinor) (x : H) : R U A (R U B x) = R U (A*B) x := by
  have e : Imprimitivity.frame A * Imprimitivity.frame B = Imprimitivity.frame (A*B) := by
    refine Motion.ext ?_ rfl
    change 0 + Matrix.mulVec (spinFrames A) 0 = (0 : Four)
    rw [Matrix.mulVec_zero,zero_add]
  exact congrArg (fun V : H ≃ₗᵢ[ℂ] H => V x) ((map_mul U _ _).symm.trans (congrArg U e))

omit [CompleteSpace H] in
theorem strong (h : Eligible U) (x : H) : Continuous (fun A => R U A x) :=
  (h.strong x).comp (continuous_induced_rng.mpr (continuous_const.prodMk continuous_id))

def average (U : SharpMass.Action H) (f : K) (x : H) : H :=
  ∫ A, f A • R U A x ∂haar

omit [CompleteSpace H] in
theorem integrable (h : Eligible U) {f : K} (hf : HasCompactSupport (⇑f)) (x : H) :
    Integrable (fun A => f A • R U A x) haar :=
  (f.continuous.smul (strong h x)).integrable_of_hasCompactSupport hf.smul_right

theorem moved (h : Eligible U) (A : Spinor) {f : K} (hf : HasCompactSupport (⇑f)) (x : H) :
    R U A (average U f x) = average U (shift A f) x := by
  unfold average
  rw [← integral_mul_left_eq_self (fun B => shift A f B • R U B x) A]
  let T : H →L[ℝ] H := (R U A).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  change T _ = _
  rw [← T.integral_comp_comm (integrable h hf x)]
  apply integral_congr_ae
  filter_upwards with B
  rw [map_smul,show T (R U B x) = _ from R_mul A B x]
  simp [shift]

def Controls (x : H) (c : ℝ) : Prop :=
  ∀ (s : Set Four) (hs : MeasurableSet s), O.ρ s ≠ ∞ →
    ‖P (data h) hs x‖ ≤ c * Real.sqrt (O.ρ.real s)

def Regular (x : H) : Prop :=
  (∃ c, 0 ≤ c ∧ Controls O x c) ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ A : Spinor in 𝓝 1, Controls O (R U A x - x) ε

theorem uniform_bound {x : H} (b : O.Bounded x) :
    ∃ c, 0 ≤ c ∧ ∀ A, Controls O (R U A x) c := by
  obtain ⟨n,b⟩ := b
  refine ⟨Real.sqrt n, Real.sqrt_nonneg _, fun A s hs fin => ?_⟩
  have z := b _ ((move A).continuous.measurable hs)
  have e : (data h).μ (R U A x) s ≤ n * O.ρ s := by
    rw [R,SharpMass.covariance, Measure.map_apply (move _).continuous.measurable hs]
    refine z.trans_eq ?_
    rw [(O.inv A).measure_preimage hs.nullMeasurableSet]
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ n),← Real.sqrt_sq (norm_nonneg _),sq_norm]
  apply Real.sqrt_le_sqrt
  have r := ENNReal.toReal_mono (by finiteness : (n:ℝ≥0∞) * O.ρ s ≠ ∞) e
  simpa [Measure.real_def,ENNReal.toReal_mul] using r

theorem average_bound {x : H} {c : ℝ} (b : ∀ A, Controls O (R U A x) c)
    {f : K} (hf : HasCompactSupport (⇑f)) :
    Controls O (average U f x) ((∫ A, ‖f A‖ ∂haar) * c) := by
  intro s hs fin
  unfold average
  rw [← (P (data h) hs).integral_comp_comm (integrable h hf x),mul_assoc,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((f.continuous.integrable_of_hasCompactSupport hf).norm.mul_const _)
  filter_upwards with A
  rw [ContinuousLinearMap.map_smul_of_tower,norm_smul]
  exact mul_le_mul_of_nonneg_left (b A s hs fin) (norm_nonneg _)

theorem regular {x : H} (b : O.Bounded x) {f : K} (hf : HasCompactSupport (⇑f)) :
    Regular O (average U f x) := by
  obtain ⟨c,hc,bd⟩ := uniform_bound O b
  refine ⟨⟨_,mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hc,
    average_bound O bd hf⟩,fun ε he => ?_⟩
  have d := (difference hf).mul_const c
  rw [zero_mul] at d
  filter_upwards [d.eventually (gt_mem_nhds he)] with A hA
  have e : R U A (average U f x) - average U f x = average U (shift A f - f) x := by
    rw [moved h A hf,average,average,average,← integral_sub
      (integrable h (shifted A hf) x) (integrable h hf x)]
    simp only [ContinuousMap.sub_apply, sub_smul]
  rw [e]
  intro s hs fin
  have sup : HasCompactSupport (⇑(shift A f - f)) := (shifted A hf).sub hf
  exact (average_bound O bd sup s hs fin).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hA) (Real.sqrt_nonneg _))

/-- Smoothing need not annihilate a chosen nonzero vector. -/
theorem nonvanishing (h : Eligible U) {x : H} (n : x ≠ 0) :
    ∃ f : K, HasCompactSupport (⇑f) ∧ average U f x ≠ 0 := by
  let z (A : Spinor) := (inner ℂ x (R U A x)).re
  have c : Continuous z := Complex.continuous_re.comp (continuous_const.inner (strong h x))
  have p : 0 < z 1 := by
    change 0 < (inner ℂ x (R U 1 x)).re
    rw [R_one,inner_self_eq_norm_sq_to_K]
    change 0 < ((‖x‖:ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr n))
  obtain ⟨f,one,zero,hf,b⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1:Spinor))) (isClosed_le c (continuous_const (y := 0)))
    (Set.disjoint_singleton_left.mpr p.not_ge)
  have cp : Continuous (fun g => f g * z g) := f.continuous.mul c
  have nn : 0 ≤ fun g => f g * z g := by
    intro g
    change 0 ≤ f g * z g
    by_cases l : z g ≤ 0
    · rw [zero l]
      simp
    exact mul_nonneg (b g).1 (le_of_not_ge l)
  have atOne : f 1 = 1 := one (Set.mem_singleton _)
  have pos : 0 < ∫ g, f g * z g ∂haar :=
    integral_pos_of_integrable_nonneg_nonzero (x := 1) cp
      (cp.integrable_of_hasCompactSupport hf.mul_right) nn (by rw [atOne,one_mul]; exact p.ne')
  refine ⟨f,hf,fun eq => pos.ne' ?_⟩
  let T := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
  have e := T.integral_comp_comm (integrable h hf x)
  change _ = T (average U f x) at e
  rw [eq,map_zero] at e
  simp only [map_smul,smul_eq_mul] at e
  exact e

theorem exists_packet : ∃ x, Regular O x ∧ x ≠ 0 := by
  obtain ⟨a,y,ne⟩ := h.nontrivial
  have yne : y ≠ 0 := by intro z; exact ne (by rw [z,map_zero])
  obtain ⟨x,b,n⟩ := O.dense.exists_mem_open (isClosed_singleton (x := (0:H))).isOpen_compl
    ⟨y,yne⟩
  obtain ⟨f,hf,nz⟩ := nonvanishing h (x := x) n
  exact ⟨_,regular O b hf,nz⟩
end
end FromAxioms.RegularPacket
