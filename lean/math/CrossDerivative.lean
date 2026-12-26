import math.Irreducible
import math.VectorIntegral

/-!
# Differentiating a holomorphic slice with parameters

Only continuity is needed for the auxiliary parameter to obtain
continuity of the derivative. For a holomorphic auxiliary parameter
the derivative stays holomorphic, by integration on one fixed circle.
-/
namespace Theory.CrossDerivative
open Complex Filter Topology Set Metric MeasureTheory
noncomputable section

variable {X : Type} [TopologicalSpace X] {x : X} {F : X → ℂ → ℂ}

theorem box {P : X × ℂ → Prop} (h : ∀ᶠ p in 𝓝 (x,0), P p) :
    ∃ U ∈ 𝓝 x, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ U, ∀ w ∈ closedBall (0:ℂ) r, P (y,w) := by
  rw [Filter.Eventually,nhds_prod_eq] at h
  obtain ⟨U,hu,V,hv,b⟩ := mem_prod_iff.mp h
  obtain ⟨r,p,a⟩ := nhds_basis_closedBall.mem_iff.mp hv
  exact ⟨U,hu,r,p,fun _ hy _ hw => b ⟨hy,a hw⟩⟩

theorem continuous (h : ∀ᶠ p in 𝓝 (x,(0:ℂ)),
    ContinuousAt (Function.uncurry F) p ∧ DifferentiableAt ℂ (F p.1) p.2) :
    ContinuousAt (fun y => deriv (F y) 0) x := by
  obtain ⟨U,u,r,p,m⟩ := box h
  have i := mem_of_mem_nhds u
  have z := mem_closedBall_self (x := (0:ℂ)) p.le
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  let B := ε/2*r
  have a : ∀ᶠ y in 𝓝 x, ∀ w ∈ closedBall (0:ℂ) r, ‖F y w - F x w‖ < B := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro w hw
    have c := (m x i w hw).1
    have fixed : ContinuousAt (fun q : X × ℂ => (x,q.2)) (x,w) :=
      continuousAt_const.prodMk continuousAt_snd
    have e : ContinuousAt (fun q : X × ℂ => ‖F q.1 q.2 - F x q.2‖) (x,w) :=
      (c.sub (c.comp (f := fun q : X × ℂ => (x,q.2)) (x := (x,w)) fixed)).norm
    exact e.tendsto.eventually_lt_const (by simp only [sub_self,norm_zero]; unfold B; positivity)
  filter_upwards [a,u] with y hy j
  have d (w : ℂ) (hw : w ∈ closedBall (0:ℂ) r) :
      DifferentiableAt ℂ (fun v => F y v-F x v) w :=
    (m y j w hw).2.sub (m x i w hw).2
  have b := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun w => F y w - F x w) p
    ⟨fun w hw => (d _ (ball_subset_closedBall hw)).differentiableWithinAt,
      fun w hw => (d _ (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt⟩
    (fun w hw => (hy _ (sphere_subset_closedBall hw)).le)
  rw [deriv_fun_sub (m y j 0 z).2 (m x i 0 z).2,show B/r = ε/2 from mul_div_cancel_right₀ _ p.ne'] at b
  rw [dist_eq_norm]
  exact b.trans_lt (half_lt_self pe)

theorem analytic {f : ℂ → ℂ → ℂ} {a : ℂ} (h : ∀ᶠ p in 𝓝 (a,(0:ℂ)),
    ContinuousAt (Function.uncurry f) p ∧ DifferentiableAt ℂ (f p.1) p.2 ∧
      DifferentiableAt ℂ (fun z => f z p.2) p.1) :
    DifferentiableAt ℂ (fun z => deriv (f z) 0) a := by
  obtain ⟨U,u,r,p,m⟩ := box h
  obtain ⟨s,q,j⟩ := nhds_basis_closedBall.mem_iff.mp u
  let T := closedBall a s
  let D := closedBall (0:ℂ) r
  have v : T ∈ 𝓝 a := closedBall_mem_nhds _ q
  have c : ContinuousOn (Function.uncurry f) (T ×ˢ D) :=
    fun y hy => (m _ (j hy.1) _ hy.2).1.continuousWithinAt
  obtain ⟨B,b⟩ := ((isCompact_closedBall a s).prod (isCompact_closedBall (0:ℂ) r)).exists_bound_of_continuousOn c
  let w := circleMap 0 r
  let A (θ : ℝ) := deriv w θ * (1 / (w θ-0)^2)
  have l (θ : ℝ) : w θ ∈ D := circleMap_mem_closedBall _ p.le _
  have n (θ : ℝ) : ‖w θ‖ = r := by
    exact (norm_circleMap_zero r θ).trans (abs_of_pos p)
  have e : Continuous A := by
    have ne (θ : ℝ) : w θ - 0 ≠ 0 := by
      rw [sub_zero,← norm_ne_zero_iff,n]; exact p.ne'
    have k : Continuous (deriv w) := by
      simp only [w,funext (deriv_circleMap (0:ℂ) r)]
      fun_prop
    exact k.mul (continuous_const.div ((continuous_circleMap _ _).sub continuous_const |>.pow 2)
      (fun θ => pow_ne_zero _ (ne θ)))
  let μ := volume.restrict (Icc 0 (2*Real.pi))
  let G (z : ℂ) (θ : ℝ) := A θ * f z (w θ)
  have H : DifferentiableAt ℂ (fun z => ∫ θ, G z θ ∂μ) a := by
    refine VectorIntegral.analytic_integral v (fun z hz => ?_)
      (fun θ z hz => (m _ (j hz) _ (l θ)).2.2.const_mul _)
      (B := fun _ => r*(1/r^2)*B) (integrableOn_const measure_Icc_lt_top.ne) (fun θ z hz => ?_)
    · have g : Continuous (fun θ => f z (w θ)) := continuous_iff_continuousAt.mpr fun θ =>
        (m _ (j hz) _ (l θ)).1.comp (f := fun t => (z,w t)) (x := θ)
          (continuousAt_const.prodMk (continuous_circleMap _ _).continuousAt)
      exact (e.mul g).aestronglyMeasurable
    have an : ‖A θ‖ = r*(1/r^2) := by
      have eq : deriv w θ = w θ * I := deriv_circleMap 0 r θ
      unfold A
      rw [eq,sub_zero,norm_mul,norm_mul,norm_div,norm_pow,norm_one,norm_I,mul_one,n]
    unfold G
    rw [norm_mul,an]
    exact mul_le_mul_of_nonneg_left (b (z,w θ) ⟨hz,l θ⟩) (by positivity)
  let J : ℂ := 2 * Real.pi * I
  have nj : J ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  refine (H.const_mul J⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [v] with z hz
  have d : DifferentiableOn ℂ (f z) D := fun w hw =>
    (m _ (j hz) _ hw).2.1.differentiableWithinAt
  have g := d.deriv_eq_smul_circleIntegral p
  rw [circleIntegral_def_Icc] at g
  have eq : (∫ θ, G z θ ∂μ) = J * deriv (f z) 0 := by
    simpa only [G,A,w,μ,J,smul_eq_mul,mul_assoc] using g
  exact (by rw [eq,inv_mul_cancel_left₀ nj])

end
end Theory.CrossDerivative
