import FromAxioms.CutPurification

/-!
# Null energy bound on a finite patch of generators

D is the relative entropy against the vacuum and S is the vacuum-
subtracted entropy. Near the cut use D = K - S with the local vacuum
modular Hamiltonian K. The contribution past a fixed cross-section
is affine in the moving endpoint. Differentiation recovers the flux
through the patch without differentiating the stress tensor.
-/
namespace FromAxioms.CutEntropy
open Filter Set Topology MeasureTheory Real
noncomputable section

theorem second {f g : ℝ → ℝ} {k : ℝ} (d : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (dg : HasDerivAt g k 0) (line : ∀ t, 0 ≤ t → f 0 + t*g 0 ≤ f t) : 0 ≤ k := by
  by_contra! hk
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < g 0 ∧ HasDerivAt f (g t) t := by
    filter_upwards [dg.tendsto_slope_zero_right.eventually (gt_mem_nhds hk),
      d.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hd ht'
    have hp : 0 < t := ht'
    refine ⟨lt_of_not_ge (fun hn => ?_),hd⟩
    rw [zero_add,smul_eq_mul] at ht
    exact (show t⁻¹*(g t-g 0) < 0 from ht).not_ge
      (mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr hn))
  obtain ⟨t,ht,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  have hp : 0 < t := ht
  have dc (x) (hx : x ∈ Icc 0 t) : HasDerivAt f (g x) x := by
    rcases hx.1.eq_or_lt with e|e
    · exact e ▸ d.self_of_nhds
    exact (hs ⟨e,hx.2⟩).2
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g hp
    (fun _ hx => (dc _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => dc _ (Ioo_subset_Icc_self hx))
  rw [sub_zero,eq_div_iff hp.ne'] at e
  linarith only [line t hp.le,e,mul_lt_mul_of_pos_right (hs ⟨hu.1,hu.2.le⟩).1 hp]

def boost (F : ℝ → ℝ) (ℏ a b u t : ℝ) :=
  a + b*t + (2*π/ℏ) * ∫ x in t..u, (x-t)*F x

def rate (F : ℝ → ℝ) (ℏ b u t : ℝ) :=
  b - (2*π/ℏ) * ∫ x in t..u, F x

theorem integral_left {F : ℝ → ℝ} (h : Continuous F) (t u : ℝ) :
    HasDerivAt (fun r => ∫ x in r..u, F x) (-F t) t :=
  intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable t u)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem boost_diff {F : ℝ → ℝ} (h : Continuous F) (ℏ a b u t : ℝ) :
    HasDerivAt (boost F ℏ a b u) (rate F ℏ b u t) t := by
  have hx : Continuous (fun x => x*F x) := continuous_id.mul h
  have e := (((hasDerivAt_id' t).const_mul b).const_add a).add
    (((integral_left hx t u).sub ((hasDerivAt_id' t).mul (integral_left h t u))).const_mul (2*π/ℏ))
  have eq : boost F ℏ a b u = fun r =>
      a + b*r + (2*π/ℏ)*((∫ x in r..u, x*F x) - r*(∫ x in r..u, F x)) := by
    funext r
    simp only [boost,sub_mul]
    rw [intervalIntegral.integral_sub (hx.intervalIntegrable r u)
      ((h.intervalIntegrable r u).const_mul r),intervalIntegral.integral_const_mul]
  rw [eq]
  convert! e using 1
  unfold rate
  ring

theorem rate_diff {F : ℝ → ℝ} (h : Continuous F) (ℏ b u : ℝ) :
    HasDerivAt (rate F ℏ b u) (2*π/ℏ*F 0) 0 := by
  simpa [rate] using! ((integral_left h 0 u).const_mul (2*π/ℏ)).const_sub b

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure Param}

/-- Regular modular data at the chosen cut. The matching of K-S to
D is local. Affine offsets a,b can absorb the part outside the patch. -/
structure Cut (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Param) (ℏ : ℝ) (F S : ℝ → ℝ) where
  D : ℝ → ℝ
  C : ℝ → ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  flux : Continuous F
  relative : D =ᶠ[𝓝 0] fun t => boost F ℏ a b u t - S t
  other : DifferentiableAt ℝ C 0
  flow : ∀ᶠ r in 𝓝[>] (0:ℝ), Nonempty (Purification H μ D C r)

theorem Cut.bound {ℏ s₂ : ℝ} {F S V : ℝ → ℝ} (K : Cut H μ ℏ F S)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt S (V t) t) (h₂ : HasDerivAt V s₂ 0) :
    s₂ ≤ 2*π/ℏ*F 0 := by
  have d : ∀ᶠ t in 𝓝 0, HasDerivAt K.D (rate F ℏ K.b K.u t - V t) t := by
    filter_upwards [hd,eventually_eventually_nhds.mpr K.relative] with t ht he
    exact ((boost_diff K.flux ℏ K.a K.b K.u t).sub ht).congr_of_eventuallyEq he
  exact sub_nonneg.mp (second d ((rate_diff K.flux ℏ K.b K.u).sub h₂)
    (support d.self_of_nhds K.other.hasDerivAt K.flow))
end
end FromAxioms.CutEntropy
