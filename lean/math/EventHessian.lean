import math.EventCoordinates

/-!
# Second order readings

At a stationary zero of a twice continuously differentiable function,
its leading quadratic value on a smooth path is half the Hessian on
the velocity. Application to a symmetric table uses only the vanishing
diagonal to obtain stationarity.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Hessian (f : V → ℝ) (x : V) := fderiv ℝ (fderiv ℝ f) x

theorem second_limit {f : V → ℝ} {c : ℝ → V}
    (a : ContDiffAt ℝ 2 f (c 0)) (b : ContDiffAt ℝ 2 c 0)
    (zero : f (c 0) = 0) (stationary : fderiv ℝ f (c 0) = 0) :
    Tendsto (fun t => f (c t) / t^2) (𝓝[≠] 0)
      (𝓝 (Hessian f (c 0) (deriv c 0) (deriv c 0) / 2)) := by
  let g := fun t => fderiv ℝ f (c t) (deriv c t)
  have dc : DifferentiableAt ℝ (deriv c) 0 :=
    ((b.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have dh := ((a.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 ((b.differentiableAt (by norm_num)).hasDerivAt)
  have dg : HasDerivAt g (Hessian f (c 0) (deriv c 0) (deriv c 0)) 0 := by
    simpa only [Function.comp_apply,stationary,zero_apply,add_zero]
      using! dh.clm_apply dc.hasDerivAt
  have g0 : g 0 = 0 := by simp [g,stationary]
  have ds : ∀ᶠ t in 𝓝[≠] (0:ℝ), HasDerivAt (f ∘ c) (g t) t := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [b.eventually (by simp), b.continuousAt.eventually (a.eventually (by simp))]
      with t ct ft
    exact ((ft.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t
      (ct.differentiableAt (by norm_num)).hasDerivAt
  have dsq (t : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE ds (Eventually.of_forall dsq) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero two_ne_zero ht
  · simpa only [Function.comp_apply,zero] using!
      ((a.comp 0 b).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  · simpa using! (dsq 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · apply (dg.tendsto_slope_zero.div_const 2).congr'
    filter_upwards with t
    simp only [zero_add,g0,sub_zero,smul_eq_mul]
    ring

theorem stationary_diagonal {f : V × V → ℝ} {x : V}
    (symm : ∀ a b, f (a,b) = f (b,a)) (zero : ∀ a, f (a,a) = 0)
    (d : DifferentiableAt ℝ f (x,x)) : fderiv ℝ f (x,x) = 0 := by
  let L := fderiv ℝ f (x,x)
  have e (v : V) : L (v,0) = L (0,v) := by
    let a := fun t : ℝ => x + t • v
    have da : HasDerivAt a v 0 := by
      simpa [a] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    have b : a 0 = x := by simp [a]
    have l : HasFDerivAt f L (a 0,x) := by rw [b]; exact d.hasFDerivAt
    have r : HasFDerivAt f L (x,a 0) := by rw [b]; exact d.hasFDerivAt
    have left := l.comp_hasDerivAt 0 (da.prodMk (hasDerivAt_const 0 x))
    have right := r.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk da)
    exact left.unique (right.congr_of_eventuallyEq (Eventually.of_forall fun t => symm (a t) x))
  have both (v : V) : L (v,v) = 0 := by
    let a := fun t : ℝ => x + t • v
    have da : HasDerivAt a v 0 := by
      simpa [a] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    have l : HasFDerivAt f L (a 0,a 0) := by simp only [a,zero_smul,add_zero]; exact d.hasFDerivAt
    exact (l.comp_hasDerivAt 0 (da.prodMk da)).unique
      ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => zero _))
  have left (v : V) : L (v,0) = 0 := by
    have a := both v
    rw [show (v,v) = (v,0)+(0,v) by simp,map_add,← e] at a
    linarith
  apply ContinuousLinearMap.ext
  rintro ⟨v,w⟩
  change L (v,w) = 0
  rw [show (v,w) = (v,0)+(0,w) by simp,map_add,← e,left,left,add_zero]

end
end Theory.EventGeometry
