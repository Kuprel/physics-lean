import FromAxioms.VectorMeasure
import FromAxioms.Stone

/-!
# Unitary groups for pointwise limits of continuous real functions

Continuous approximants to the frequency need no uniform bound. Their
phases are unitary and the scalar vector measures give strong convergence.
-/

namespace FromAxioms.SpectralPhases
noncomputable section
open MeasureTheory Filter Topology Complex
open scoped InnerProductSpace ComplexConjugate

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

structure Frequency (X : Type*) [TopologicalSpace X] where
  f : X → ℝ
  seq : ℕ → C(X,ℝ)
  lim : ∀ z, Tendsto (fun n => seq n z) atTop (𝓝 (f z))

variable (p : Frequency X)

def wave (q t : ℝ) := exp (↑(q*t)*I)

theorem modulus (q t : ℝ) : ‖wave q t‖ = 1 := by simp [wave,norm_exp]

def phase (n : ℕ) (t : ℝ) : C(X,ℂ) :=
  ⟨fun z => wave (p.seq n z) t,by unfold wave;fun_prop⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem phase_limit (z : X) (t : ℝ) :
    Tendsto (fun n => phase p n t z) atTop (𝓝 (wave (p.f z) t)) :=
  (show Continuous (fun q => wave q t) by unfold wave;fun_prop).continuousAt.tendsto.comp
    (p.lim z)

theorem square (x : H) (g : C(X,ℂ)) :
    ‖Φ g x‖ ^ 2 = ∫ z, ‖g z‖^2 ∂VectorMeasure.law Φ x := by
  have h := VectorMeasure.integral_real Φ x (star g * g)
  rw [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] at h
  have hn : (⟪Φ g x,Φ g x⟫_ℂ).re = ‖Φ g x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [hn] at h
  rw [← h]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change ((star g * g) z).re = ‖g z‖^2
  rw [ContinuousMap.mul_apply,ContinuousMap.star_apply,mul_comm,star_def,mul_conj,
    normSq_eq_norm_sq,ofReal_re]

theorem unit (x : H) (n : ℕ) (t : ℝ) : ‖Φ (phase p n t) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [square]
  have e := square Φ x 1
  rw [map_one,one_apply_eq_self] at e
  rw [e]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp [phase,modulus])

theorem converges (t : ℝ) (x : H) :
    ∃ y, Tendsto (fun n => Φ (phase p n t) x) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  let g := fun n : ℕ × ℕ => phase p n.1 t - phase p n.2 t
  have e : Tendsto (fun n => ∫ z, ‖g n z‖^2 ∂VectorMeasure.law Φ x)
      atTop (𝓝 (∫ _ : X, (0:ℝ) ∂VectorMeasure.law Φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2^2)
      (.of_forall fun n => ((g n).continuous.norm.pow 2).aestronglyMeasurable)
      (.of_forall fun n => ae_of_all _ fun z => ?_) (integrable_const _) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖phase p n.1 t z - phase p n.2 t z‖ ≤ (2:ℝ)
      exact (norm_sub_le _ _).trans (by norm_num [phase,modulus])
    refine ae_of_all _ fun z => ?_
    have a : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.1
    have b : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.2
    have l := phase_limit p z t
    simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using!
      (((l.comp a).sub (l.comp b)).norm.pow 2)
  simp only [integral_zero,← square, g,map_sub,sub_apply,← dist_eq_norm] at e
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using e.sqrt

def act (t : ℝ) (x : H) := (converges Φ p t x).choose

theorem limit (t : ℝ) (x : H) :
    Tendsto (fun n => Φ (phase p n t) x) atTop (𝓝 (act Φ p t x)) :=
  (converges Φ p t x).choose_spec

theorem zero (x : H) : act Φ p 0 x = x := by
  have e (n : ℕ) : phase p n 0 = 1 := by ext z : 1; simp [phase,wave]
  exact tendsto_nhds_unique (limit Φ p 0 x) (by simp only [e,map_one,one_apply_eq_self];exact tendsto_const_nhds)

theorem add (s t : ℝ) (x : H) :
    act Φ p (s+t) x = act Φ p s (act Φ p t x) := by
  have e (n : ℕ) : phase p n (s+t) = phase p n s * phase p n t := by
    ext z : 1
    simp [phase,wave,mul_add,add_mul,exp_add]
  have h := (limit Φ p (s+t) x).dist (limit Φ p s (act Φ p t x))
  have a (n : ℕ) : dist (Φ (phase p n (s+t)) x) (Φ (phase p n s) (act Φ p t x)) =
      dist (Φ (phase p n t) x) (act Φ p t x) := by
    rw [e,map_mul,mul_apply_eq_comp,dist_eq_norm,← map_sub,unit,dist_eq_norm]
  simp_rw [a] at h
  exact dist_eq_zero.mp (tendsto_nhds_unique h
    (tendsto_iff_dist_tendsto_zero.mp (limit Φ p t x)))

def rotation (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := act Φ p t
  invFun := act Φ p (-t)
  left_inv x := by rw [← add,neg_add_cancel,zero]
  right_inv x := by rw [← add,add_neg_cancel,zero]
  map_add' x y := by
    apply tendsto_nhds_unique (limit Φ p t (x+y))
    simp only [map_add]
    exact (limit Φ p t x).add (limit Φ p t y)
  map_smul' c x := by
    apply tendsto_nhds_unique (limit Φ p t (c • x))
    simp only [map_smul,RingHom.id_apply]
    exact tendsto_const_nhds.smul (limit Φ p t x)
  norm_map' x := by
    apply tendsto_nhds_unique (limit Φ p t x).norm
    simp only [unit]
    exact tendsto_const_nhds

theorem amplitude (x : H) (t : ℝ) :
    ⟪x,rotation Φ p t x⟫_ℂ = ∫ z, wave (p.f z) t ∂VectorMeasure.law Φ x := by
  apply tendsto_nhds_unique ((tendsto_const_nhds (x:=x)).inner (𝕜:=ℂ) (limit Φ p t x))
  simp_rw [← VectorMeasure.integral]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun n => (phase p n t).continuous.aestronglyMeasurable)
    (.of_forall fun n => ae_of_all _ fun z => (modulus _ _).le)
    (integrable_const _) (ae_of_all _ fun z => phase_limit p z t)

theorem strong (x : H) : Continuous (fun t => rotation Φ p t x) := by
  have cm : Measurable p.f := measurable_of_tendsto_metrizable
    (fun n => (p.seq n).continuous.measurable) (tendsto_pi_nhds.mpr p.lim)
  have c : Continuous (fun t => ⟪x,rotation Φ p t x⟫_ℂ) := by
    simp_rw [amplitude]
    refine continuous_of_dominated (bound:=fun _ => 1) (fun t => ?_)
      (fun t => ae_of_all _ fun z => (modulus _ _).le)
      (integrable_const _) (ae_of_all _ fun z => by unfold wave;fun_prop)
    exact ((show Continuous (fun q => wave q t) by unfold wave;fun_prop).measurable.comp
      cm).aestronglyMeasurable
  refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h : Continuous (fun t => ‖x‖^2 - 2*(⟪x,rotation Φ p (t-s) x⟫_ℂ).re + ‖x‖^2) :=
    (continuous_const.sub (continuous_const.mul (continuous_re.comp
      (c.comp (continuous_id.sub continuous_const))))).add continuous_const
  have e (t : ℝ) : dist (rotation Φ p t x) (rotation Φ p s x) =
      Real.sqrt (‖x‖^2 - 2*(⟪x,rotation Φ p (t-s) x⟫_ℂ).re + ‖x‖^2) := by
    have d : rotation Φ p s (rotation Φ p (t-s) x) = rotation Φ p t x := by
      change act Φ p s (act Φ p (t-s) x) = act Φ p t x
      rw [← add,show s+(t-s)=t by ring]
    conv_lhs => rw [← d]
    rw [(rotation Φ p s).isometry.dist_eq,dist_comm,dist_eq_norm,
      ← Real.sqrt_sq (norm_nonneg (x-rotation Φ p (t-s) x)),norm_sub_sq (𝕜:=ℂ),
      LinearIsometryEquiv.norm_map]
    rfl
  have d : Continuous (fun t => dist (rotation Φ p t x) (rotation Φ p s x)) := by
    simp_rw [e];exact h.sqrt
  simpa only [dist_self] using d.tendsto s

def flow : Stone.Flow H := ⟨rotation Φ p,zero Φ p,add Φ p,strong Φ p⟩

end
end FromAxioms.SpectralPhases
