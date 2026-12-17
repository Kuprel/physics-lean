import Mathlib
import FromAxioms.SchwartzMoves
import FromAxioms.SchwartzComplete

/-!
# Passing a time filter to a tempered boundary

A sequence of regular waves converges as distributions on the joint
Schwartz space. Uniform boundedness and the polynomial cost of translating
a test allow integration along a translation orbit before taking the limit.
No uniform bound on the waves near the boundary is needed.
-/

set_option autoImplicit false

namespace FromAxioms.WilsonBoundary
open MeasureTheory Set Filter SchwartzMoves
open scoped Topology SchwartzMap
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A common continuous seminorm bounds all the approaching
distributions. Pointwise convergence on *every* joint test is used here. -/
theorem uniform {L : ℕ → 𝓢(X,ℂ) →L[ℝ] ℂ} {S : 𝓢(X,ℂ) → ℂ}
    (h : ∀ f, Tendsto (fun n => L n f) atTop (𝓝 (S f))) :
    ∃ p : Seminorm ℝ 𝓢(X,ℂ), Continuous p ∧ ∀ n f, ‖L n f‖ ≤ p f := by
  have : CompleteSpace 𝓢(X,ℂ) := SchwartzComplete.complete
  have : (uniformity 𝓢(X,ℂ)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  let q := fun n => (normSeminorm ℝ ℂ).comp (L n).toLinearMap
  have hb : BddAbove (range q) :=
    Seminorm.bddAbove_range_iff.mpr fun f => (h f).norm.bddAbove_range
  let p := ⨆ n, q n
  have e (n : ℕ) (f : 𝓢(X,ℂ)) : ‖L n f‖ ≤ p f := (le_ciSup hb n) f
  refine ⟨p, p.continuous_of_lowerSemicontinuous ?_, e⟩
  intro f a ha
  change a < (⨆ n, q n) f at ha
  rw [Seminorm.iSup_apply hb] at ha
  obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup ha
  have w : a < ‖L n f‖ := hn
  filter_upwards [((L n).continuous.norm.tendsto f).eventually_const_lt w] with g hg
  exact lt_of_lt_of_le hg (e n g)

theorem moving_bound (φ : 𝓢(ℝ,ℂ)) (f : 𝓢(X,ℂ)) (v : X) (d k n : ℕ) (t : ℝ) :
    (1+‖t‖)^d * ‖φ t‖ * SchwartzMap.seminorm ℝ k n (move (t • v) f)
      ≤ cost (d+k) 0 φ * (1+‖v‖)^k * cost k n f := by
  have u : 1+‖t • v‖ ≤ (1+‖t‖)*(1+‖v‖) := by
    rw [norm_smul]
    linarith [norm_nonneg t,norm_nonneg v]
  have a := weight (d+k) 0 φ t
  rw [norm_iteratedFDeriv_zero,pow_add] at a
  have b := (growth k n f (t • v)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u k) (pos _ _ _))
  rw [mul_pow] at b
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (1+‖t‖)^d * ‖φ t‖)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (1+‖v‖)^k)) (pos _ _ _))
  exact le_of_eq (by ring)

/-- Even after an arbitrary polynomial weight in t, the translated joint
test multiplied by the norm of a Schwartz time profile tends to zero. -/
theorem rapid (φ : 𝓢(ℝ,ℂ)) (f : 𝓢(X,ℂ)) (v : X) (d : ℕ) :
    Tendsto (fun t : ℝ => ((1+‖t‖)^d * ‖φ t‖) • move (t • v) f)
      (cocompact ℝ) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ X ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  have l : Tendsto (fun t : ℝ => 1+‖t‖) (cocompact ℝ) atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_norm_cocompact_atTop
  let A := cost (d+1+k) 0 φ * (1+‖v‖)^k * cost k n f
  filter_upwards [l.eventually (eventually_gt_atTop (A/ε))] with t ht
  rw [sub_zero,SchwartzMap.schwartzSeminormFamily_apply,map_smul_eq_mul,
    Real.norm_of_nonneg (by positivity)]
  have a := moving_bound φ f v (d+1) k n t
  rw [pow_succ',mul_assoc,mul_assoc] at a
  rw [mul_assoc]
  exact lt_of_mul_lt_mul_left (a.trans_lt ((div_lt_iff₀ hε).mp ht)) (by positivity : 0 ≤ 1+‖t‖)

theorem integrable_orbit (φ : 𝓢(ℝ,ℂ)) (f : 𝓢(X,ℂ)) (v : X)
    (p : Seminorm ℝ 𝓢(X,ℂ)) (hp : Continuous p) :
    Integrable (fun t : ℝ => ‖φ t‖ * p (move (t • v) f)) := by
  let μ := (volume : Measure ℝ)
  let k := μ.integrablePower
  have r := (hp.tendsto 0).comp (rapid φ f v k)
  rw [map_zero] at r
  have c : Continuous (fun t : ℝ => move (t • v) f) :=
    (orbit f).comp (continuous_id.smul continuous_const)
  let q := fun t : ℝ => (1+‖t‖)^k * (‖φ t‖ * p (move (t • v) f))
  have e (t : ℝ) : p (((1+‖t‖)^k * ‖φ t‖) • move (t • v) f) = q t := by
    rw [map_smul_eq_mul,Real.norm_of_nonneg (by positivity),mul_assoc]
  have l : Tendsto q (cocompact ℝ) (𝓝 0) := r.congr fun t => e t
  obtain ⟨K,hK,b⟩ := mem_cocompact.mp (l.eventually_lt_const zero_lt_one)
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => by
    exact (((continuous_const.add continuous_norm).pow k).mul
      (φ.continuous.norm.mul (hp.comp c))).continuousAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image cq.continuousOn
  have bound (t : ℝ) : q t ≤ max B 1 := by
    by_cases ht : t ∈ K
    · exact le_max_of_le_left (hB ⟨t,ht,rfl⟩)
    · exact le_max_of_le_right (le_of_lt (b ht))
  refine (μ.integrable_pow_neg_integrablePower.const_mul (max B 1)).mono'
    (φ.continuous.norm.mul (hp.comp c)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  change ‖‖φ t‖ * p (move (t • v) f)‖ ≤ max B 1 * (1+‖t‖)^(-(k:ℝ))
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (apply_nonneg _ _)),
    Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv]
  exact (le_div_iff₀' (by positivity)).mpr (bound t)

/-- Testing the translation orbit commutes with a pointwise limit of
tempered distributions. No estimate uniform in the cutoff is assumed. -/
theorem exchange {L : ℕ → 𝓢(X,ℂ) →L[ℝ] ℂ} {S : 𝓢(X,ℂ) → ℂ}
    (h : ∀ f, Tendsto (fun n => L n f) atTop (𝓝 (S f)))
    (φ : 𝓢(ℝ,ℂ)) (f : 𝓢(X,ℂ)) (v : X) :
    Tendsto (fun n => ∫ t : ℝ, φ t * L n (move (t • v) f)) atTop
      (𝓝 (∫ t : ℝ, φ t * S (move (t • v) f))) := by
  obtain ⟨p,hp,hb⟩ := uniform h
  have c : Continuous (fun t : ℝ => move (t • v) f) :=
    (orbit f).comp (continuous_id.smul continuous_const)
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (φ.continuous.mul ((L n).continuous.comp c)).aestronglyMeasurable)
    (integrable_orbit φ f v p hp) (fun n => ae_of_all _ fun t => ?_)
    (ae_of_all _ fun t => tendsto_const_nhds.mul (h _))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb n _) (norm_nonneg _)

/-- A continuously parametrized family of tempered distributions can
be tested after averaging translations. Thus vanishing almost everywhere
in a measure of full support includes individual phases of measure zero. -/
theorem everywhere {Y : Type*} [TopologicalSpace Y] [SequentialSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} [μ.IsOpenPosMeasure] (S : Y → 𝓢(X,ℂ) →L[ℂ] ℂ)
    (c : ∀ g, Continuous (fun i => S i g))
    (φ : 𝓢(ℝ,ℂ)) (f : 𝓢(X,ℂ)) (v : X)
    (h : ∀ᵐ i ∂μ, (∫ t : ℝ, φ t * S i (move (t • v) f)) = 0) (i : Y) :
    (∫ t : ℝ, φ t * S i (move (t • v) f)) = 0 := by
  let F := fun j => ∫ t : ℝ, φ t * S j (move (t • v) f)
  have a : Continuous F := by
    apply continuous_iff_seqContinuous.mpr
    intro a b hab
    exact exchange (L := fun k => (S (a k)).restrictScalars ℝ) (S := S b)
      (fun g => (c g).continuousAt.tendsto.comp hab) φ f v
  exact congrFun (Measure.eq_of_ae_eq (μ := μ) (g := fun _ => (0:ℂ)) h a continuous_const) i

variable [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem density_integrable {W : X → ℂ} {A : ℝ} (c : Continuous W) (b : ∀ x, ‖W x‖ ≤ A)
    (f : 𝓢(X,ℂ)) : Integrable (fun x => W x * f x) := by
  apply (f.integrable.norm.const_mul A).mono' (c.mul f.continuous).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (b x) (norm_nonneg _)

theorem density {W : X → ℂ} (c : Continuous W) (h : ∃ A : ℝ, ∀ x, ‖W x‖ ≤ A) :
    ∃ L : 𝓢(X,ℂ) →L[ℝ] ℂ, ∀ f, L f = ∫ x, W x * f x := by
  obtain ⟨A,b⟩ := h
  have a := (norm_nonneg _).trans (b 0)
  refine ⟨SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ x, W x * f x) ?_ ?_ ?_,fun _ => rfl⟩
  · intro f g
    simp only [add_apply,mul_add]
    exact integral_add (density_integrable c b f) (density_integrable c b g)
  · intro r f
    simp only [smul_apply, mul_smul_comm, RingHom.id_apply]
    exact integral_smul _ _
  · obtain ⟨k,C,hC,u⟩ := SchwartzMap.norm_toLp_le_seminorm ℝ ℂ 1 (volume : Measure X)
    refine ⟨Finset.Iic (k,0),A*C,mul_nonneg a hC,fun f => ?_⟩
    refine (norm_integral_le_of_norm_le (f.integrable.norm.const_mul A) ?_).trans ?_
    · exact ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (b x) (norm_nonneg _)
    · rw [integral_const_mul,← SchwartzMap.norm_toLp_one,mul_assoc]
      exact mul_le_mul_of_nonneg_left (u f) a

/-- The zero tested time integral of a regular wave implies the
zero tested time integral of its pairing with a translated joint test. -/
theorem smear {W : X → ℂ} (c : Continuous W) (b : ∃ A : ℝ, ∀ x, ‖W x‖ ≤ A)
    (φ : 𝓢(ℝ,ℂ)) (f : 𝓢(X,ℂ)) (v : X)
    (a : ∀ x, (∫ t : ℝ, φ t * W (x + t • v)) = 0) :
    (∫ t : ℝ, φ t * ∫ x, W x * move (t • v) f x) = 0 := by
  obtain ⟨A,hA⟩ := b
  let G := fun (t : ℝ) (x : X) => φ t * W (x + t • v) * f x
  have i : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine ((φ.integrable.norm.mul_const A).mul_prod f.integrable.norm).mono'
      (show Continuous (Function.uncurry G) by unfold Function.uncurry G; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry,G,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)) (norm_nonneg _)
  have e (t : ℝ) : φ t * (∫ x, W x * move (t • v) f x) = ∫ x, G t x := by
    rw [← integral_add_right_eq_self _ (t • v),← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change φ t * (W (x + t • v) * f (x + t • v - t • v)) = _
    rw [add_sub_cancel_right,← mul_assoc]
  simp_rw [e]
  rw [integral_integral_swap i]
  simp only [G,integral_mul_const,a,zero_mul,integral_zero]

/-- Passage from positive heights to a distributional boundary. Each
height may have an unrelated pointwise bound. The limit remains a pairing
with translated test functions, avoiding a pointwise boundary assumption. -/
theorem boundary {W : ℝ → X → ℂ} {S : 𝓢(X,ℂ) → ℂ}
    (c : ∀ r, 0 < r → Continuous (W r))
    (b : ∀ r, 0 < r → ∃ A : ℝ, ∀ x, ‖W r x‖ ≤ A)
    (h : ∀ f : 𝓢(X,ℂ), Tendsto (fun r : ℝ => ∫ x, W r x * f x) (𝓝[>] 0) (𝓝 (S f)))
    (φ : 𝓢(ℝ,ℂ)) (f : 𝓢(X,ℂ)) (v : X)
    (a : ∀ r, 0 < r → ∀ x, (∫ t : ℝ, φ t * W r (x + t • v)) = 0) :
    (∫ t : ℝ, φ t * S (move (t • v) f)) = 0 := by
  let R := fun k : ℕ => 1 / ((k:ℝ)+1)
  have p (k) : 0 < R k := by unfold R; positivity
  have t : Tendsto R atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall p⟩
  choose L e using fun k => density (c _ (p k)) (b _ (p k))
  have lim (g : 𝓢(X,ℂ)) : Tendsto (fun n => L n g) atTop (𝓝 (S g)) :=
    ((h g).comp t).congr fun n => (e n g).symm
  refine tendsto_nhds_unique (exchange lim φ f v) (tendsto_const_nhds.congr fun k => ?_)
  simp_rw [e k]
  exact (smear (c _ (p k)) (b _ (p k)) φ f v (a _ (p k))).symm

end
end FromAxioms.WilsonBoundary
