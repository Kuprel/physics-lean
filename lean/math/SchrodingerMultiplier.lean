import math.SchrodingerLimits
import math.SchrodingerWeak

/-!
# Real multiplication operators in spectral coordinates

Conjugate multiplication by `exp (-i t ω)` through any Hilbert space
isometry onto a complex L² space. Measurability and reality of `ω`
suffice, without any boundedness condition. The derivative domain is
exactly the set where multiplying by `ω` still gives an L² function.
-/
namespace Theory.SchrodingerMath.Multiplier
noncomputable section
open MeasureTheory Filter Topology Complex

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (R : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) {ω : X → ℝ} (h : Measurable ω)

/-- A scalar mode with real frequency. -/
def phase (r t : ℝ) : ℂ := exp (↑(-(t * r)) * I)

theorem phase_norm (r t : ℝ) : ‖phase r t‖ = 1 := norm_exp_ofReal_mul_I _

theorem phase_add (r t s : ℝ) : phase r (t+s) = phase r t * phase r s := by
  simp only [phase,add_mul,neg_add,ofReal_add,exp_add]

theorem phase_rate (r t : ℝ) :
    HasDerivAt (phase r) ((-I * r) * phase r t) t := by
  refine (((((hasDerivAt_id' t).mul_const r).neg).ofReal_comp.mul_const I).cexp).congr_deriv ?_
  simp only [phase,Pi.neg_apply,one_mul,ofReal_neg]
  ring

theorem phase_distance (r t : ℝ) : ‖phase r t - phase r 0‖ ≤ |r| * |t| := by
  have b (s : ℝ) : ‖deriv (phase r) s‖ ≤ |r| := by simp [(phase_rate r s).deriv,phase_norm]
  simpa only [Real.norm_eq_abs,sub_zero] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (phase_rate r s).differentiableAt)
      (fun s _ => b s) (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ 0) (Set.mem_univ t)

include h in
theorem mode_mem (t : ℝ) (u : E) :
    MemLp (fun x => phase (ω x) t * R u x) 2 μ := by
  have hm : Measurable (fun x => phase (ω x) t * R u x) := by
    have hf := (Lp.stronglyMeasurable (R u)).measurable
    unfold phase
    fun_prop
  apply (Lp.memLp (R u)).of_le hm.aestronglyMeasurable
  exact Eventually.of_forall fun x => by simp [phase_norm]

def act (t : ℝ) (u : E) : E := R.symm ((mode_mem R h t u).toLp _)

theorem formula (t : ℝ) (u : E) :
    ⇑(R (act R h t u)) =ᵐ[μ] fun x => phase (ω x) t * R u x := by
  rw [act,LinearIsometryEquiv.apply_symm_apply]
  exact (mode_mem R h t u).coeFn_toLp

theorem isometry (t : ℝ) (u : E) : ‖act R h t u‖ = ‖u‖ := by
  rw [← R.norm_map,← R.norm_map u]
  have eq : ∀ᵐ x ∂μ, ‖R (act R h t u) x‖ = ‖R u x‖ := by
    filter_upwards [formula R h t u] with x hx
    rw [hx,norm_mul,phase_norm,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (eq.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (eq.mono fun _ e => e.ge))

theorem zero (u : E) : act R h 0 u = u := by
  apply R.injective
  apply Lp.ext
  filter_upwards [formula R h 0 u] with x hx
  simp [hx,phase]

theorem compose (t s : ℝ) (u : E) : act R h (t+s) u = act R h t (act R h s u) := by
  apply R.injective
  apply Lp.ext
  filter_upwards [formula R h (t+s) u,formula R h t (act R h s u),formula R h s u] with x a b c
  rw [a,b,c,phase_add,mul_assoc]

def unitary (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun := act R h t
  map_add' u v := by
    apply R.injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [formula R h t (u+v),formula R h t u,formula R h t v,
      Lp.coeFn_add (R u) (R v),Lp.coeFn_add (R (act R h t u)) (R (act R h t v))] with x a b c d e
    rw [a,map_add,d,e,Pi.add_apply,Pi.add_apply,b,c,mul_add]
  map_smul' c u := by
    apply R.injective
    rw [RingHom.id_apply,map_smul]
    apply Lp.ext
    filter_upwards [formula R h t (c • u),formula R h t u,Lp.coeFn_smul c (R u),
      Lp.coeFn_smul c (R (act R h t u))] with x a b d e
    rw [a,map_smul,d,e,Pi.smul_apply,Pi.smul_apply,b,smul_eq_mul,smul_eq_mul,mul_left_comm]
  invFun := act R h (-t)
  left_inv u := by rw [← compose,neg_add_cancel,zero]
  right_inv u := by rw [← compose,add_neg_cancel,zero]
  norm_map' := isometry R h t

theorem strong (u : E) : Continuous (fun t => act R h t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have lim : Tendsto (fun s => R (act R h s u)) (𝓝 t) (𝓝 (R (act R h t u))) := by
    apply l2_limit (fun s => formula R h s u)
    · apply Eventually.of_forall
      intro s
      filter_upwards [formula R h t u] with x hx
      simp [hx,phase_norm]
    · filter_upwards [formula R h t u] with x hx
      rw [hx]
      exact ((phase_rate (ω x) t).continuousAt.mul continuousAt_const).tendsto
  simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using!
    (R.symm.continuous.tendsto _).comp lim

def flow : Stone.Flow E where
  U := unitary R h
  zero := zero R h
  add := compose R h
  strong := strong R h

end
end Theory.SchrodingerMath.Multiplier
