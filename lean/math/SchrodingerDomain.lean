import math.SchrodingerMultiplier

/-!
# The full domain of a measurable real multiplier

The scalar difference quotients have a pointwise limit. When this is
in L², dominated convergence gives the norm derivative. Conversely,
any norm derivative must be that same pointwise limit almost everywhere.
-/
namespace Theory.SchrodingerMath.Multiplier
noncomputable section
open MeasureTheory Filter Topology Complex

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (R : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) {ω : X → ℝ} (h : Measurable ω)

private def slopeAt (r : ℝ) (z : ℂ) (s : ℝ) : ℂ :=
  s⁻¹ • (phase r s * z - phase r 0 * z)

private theorem slope_bound (r : ℝ) (z : ℂ) {s : ℝ} (hs : s ≠ 0) :
    ‖slopeAt r z s‖ ≤ ‖-I * (r * z)‖ := by
  rw [slopeAt,← sub_mul,norm_smul,norm_inv,norm_mul,norm_mul,norm_neg,norm_I,one_mul,
    norm_mul,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,inv_mul_le_iff₀ (abs_pos.mpr hs)]
  rw [← mul_assoc,mul_comm |s|]
  exact mul_le_mul_of_nonneg_right (phase_distance r s) (norm_nonneg _)

private theorem slope_limit (r : ℝ) (z : ℂ) :
    Tendsto (slopeAt r z) (𝓝[≠] 0) (𝓝 (-I * (r * z))) := by
  have d : HasDerivAt (fun t => phase r t * z) (-I * (r * z)) 0 := by
    refine ((phase_rate r 0).mul_const z).congr_deriv ?_
    simp [phase,mul_assoc]
  simpa only [zero_add] using! hasDerivAt_iff_tendsto_slope_zero.mp d

/-- No a priori integrability of the energy-weighted function is assumed. -/
theorem derivative_iff (u v : E) :
    HasDerivAt (fun t => act R h t u) (-I • v) 0 ↔
      ⇑(R v) =ᵐ[μ] fun x => (ω x : ℂ) * R u x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  let d (s : ℝ) := s⁻¹ • (act R h s u - act R h 0 u)
  let q (s : ℝ) (x : X) := slopeAt (ω x) (R u x) s
  let w (x : X) := -I * ((ω x : ℂ) * R u x)
  have rep (s : ℝ) : ⇑(R (d s)) =ᵐ[μ] q s := by
    unfold d
    rw [← Complex.coe_smul,map_smul,map_sub]
    filter_upwards [Lp.coeFn_smul ((s⁻¹ : ℝ) : ℂ) (R (act R h s u) - R (act R h 0 u)),
      Lp.coeFn_sub (R (act R h s u)) (R (act R h 0 u)),formula R h s u,formula R h 0 u]
      with x a b c e
    simp only [q,slopeAt,a,Pi.smul_apply,b,Pi.sub_apply,c,e,← Complex.coe_smul]
  have lim : ∀ᵐ x ∂μ, Tendsto (fun s => q s x) (𝓝[≠] 0) (𝓝 (w x)) :=
    Eventually.of_forall fun x => slope_limit _ _
  have target : ⇑(R (-I • v)) =ᵐ[μ] fun x => -I * R v x := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  constructor
  · intro hd
    have hh : Tendsto (fun s => R (d s)) (𝓝[≠] 0) (𝓝 (R (-I • v))) :=
      (R.continuous.tendsto _).comp hd
    filter_upwards [l2_identify rep hh lim,target] with x eq te
    exact mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (te.symm.trans eq)
  · intro hv
    have he : ⇑(R (-I • v)) =ᵐ[μ] w := by
      filter_upwards [target,hv] with x eq ex
      rw [eq,ex]
    have hh : Tendsto (fun s => R (d s)) (𝓝[≠] 0) (𝓝 (R (-I • v))) := by
      refine l2_limit rep ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        filter_upwards [he] with x hx
        rw [hx]
        exact slope_bound _ _ hs
      · filter_upwards [he,lim] with x hx l
        rwa [hx]
    simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply,d] using!
      (R.symm.continuous.tendsto _).comp hh

/-- The graph, including both directions of the domain test. -/
theorem graph (u v : E) :
    (u,v) ∈ (Stone.generator (flow R h)).graph ↔
      ⇑(R v) =ᵐ[μ] fun x => (ω x : ℂ) * R u x := by
  rw [← derivative_iff R h,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact Stone.at_zero (flow R h) z
  · intro d
    let x : (Stone.generator (flow R h)).domain := ⟨u,d.differentiableAt⟩
    exact ⟨x,rfl,smul_right_injective E (neg_ne_zero.mpr I_ne_zero)
      ((Stone.at_zero (flow R h) x).unique d)⟩

theorem domain (u : E) :
    u ∈ (Stone.generator (flow R h)).domain ↔
      MemLp (fun x => (ω x : ℂ) * R u x) 2 μ := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨v,hv⟩
    exact MemLp.ae_eq ((graph R h u v).mp hv) (Lp.memLp (R v))
  · intro m
    refine ⟨R.symm (m.toLp _),(graph R h _ _).mpr ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact m.coeFn_toLp

theorem differentiable (u : E) (t : ℝ) :
    DifferentiableAt ℝ (fun s => act R h s u) t ↔
      MemLp (fun x => (ω x : ℂ) * R u x) 2 μ :=
  (Stone.domain_iff (flow R h) u t).symm.trans (domain R h u)

/-- Every initial value has exactly one weak trajectory, described
pointwise in spectral coordinates separately at each time. -/
theorem weak_solution [CompleteSpace E] (u : E) (ψ : ℝ → E) :
    ψ 0 = u ∧ Weak (Stone.generator (flow R h)) ψ ↔
      ∀ t, ⇑(R (ψ t)) =ᵐ[μ] fun x => phase (ω x) t * R u x := by
  rw [weak_iff_orbit]
  constructor
  · rintro ⟨hz,he⟩ t
    rw [he,hz]
    exact formula R h t u
  · intro e
    have eq (t : ℝ) : ψ t = act R h t u :=
      R.injective (Lp.ext ((e t).trans (formula R h t u).symm))
    have hz := (eq 0).trans (zero R h u)
    exact ⟨hz,fun t => by rw [hz]; exact eq t⟩

end
end Theory.SchrodingerMath.Multiplier
