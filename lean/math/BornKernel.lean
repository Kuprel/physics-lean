import math.ShortRangeScattering

/-!
# The outgoing kernel on a bounded region

We keep the factor 1/(4π) outside the kernel. Its singularity is
integrable in dimension three. The norm bound on a ball is independent
of frequency.
-/
namespace Theory.SchrodingerMath.Born
open Complex MeasureTheory Filter Metric Scattering
open scoped Real Topology InnerProductSpace BoundedContinuousFunction
noncomputable section

abbrev Field := Three →ᵇ ℂ

def green (p : ℝ) (z : Three) := exp (↑(p * ‖z‖) * I) * (↑‖z‖ : ℂ)⁻¹

@[simp] theorem norm_green (p : ℝ) (z : Three) : ‖green p z‖ = ‖z‖⁻¹ := by
  unfold green
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  simp

theorem meas_green (p : ℝ) : Measurable (green p) := by
  unfold green
  fun_prop

def plane (k : Three) : Field :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => exp (↑⟪k,x⟫_ℝ * I))
    (by fun_prop) 1 (by intro x; simp)

@[simp] theorem norm_plane (k x : Three) : ‖plane k x‖ = 1 := by
  change ‖exp (↑⟪k,x⟫_ℝ * I)‖ = 1
  simp

theorem radius {A : Type*} [Zero A] {u : Three → A} (hu : HasCompactSupport u) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, u x ≠ 0 → ‖x‖ < R := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0:Three)).mp hu.isCompact.isBounded
  refine ⟨max 1 R,by positivity,fun x hx => ?_⟩
  exact lt_of_lt_of_le (mem_ball_zero_iff.mp (hR (subset_closure hx))) (le_max_right _ _)

def mass (R : ℝ) := ∫ z in ball (0:Three) R, ‖z‖⁻¹

theorem mass_nonneg (R : ℝ) : 0 ≤ mass R :=
  integral_nonneg fun _ => by positivity

theorem locally (R : ℝ) : IntegrableOn (fun z : Three => ‖z‖⁻¹) (ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (by simp [Three]) (α := 1) (C := 1)
    (by simp [Three]) ?_ (by fun_prop)
  filter_upwards with z
  simp [Real.rpow_neg (norm_nonneg _)]

def localField (R p : ℝ) (u : Field) (x : Three) :=
  ∫ z in ball (0:Three) R, green p z * u (x-z)

theorem local_bound (p : ℝ) (u : Field) (x z : Three) :
    ‖green p z * u (x-z)‖ ≤ ‖z‖⁻¹ * ‖u‖ := by
  rw [norm_mul,norm_green]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (by positivity)

theorem local_integrable (R p : ℝ) (u : Field) (x : Three) :
    IntegrableOn (fun z => green p z * u (x-z)) (ball 0 R) := by
  refine ((locally R).integrable.mul_const ‖u‖).mono' ?_ (.of_forall (local_bound p u x))
  have := meas_green p
  fun_prop

theorem local_norm (R p : ℝ) (u : Field) (x : Three) :
    ‖localField R p u x‖ ≤ mass R * ‖u‖ := by
  unfold mass
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le ((locally R).integrable.mul_const ‖u‖)
    (.of_forall (local_bound p u x))

theorem local_continuous (R p : ℝ) (u : Field) : Continuous (localField R p u) := by
  apply continuous_of_dominated _ (fun x => .of_forall (local_bound p u x))
    ((locally R).integrable.mul_const ‖u‖)
  · filter_upwards with z
    fun_prop
  · intro x
    have := meas_green p
    fun_prop

def truncated (R p : ℝ) (u : Field) : Field :=
  .ofNormedAddCommGroup _ (local_continuous R p u) _ (local_norm R p u)

theorem truncated_le (R p : ℝ) (u : Field) : ‖truncated R p u‖ ≤ mass R * ‖u‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (mass_nonneg R) (norm_nonneg u))).mpr
    (local_norm R p u)

theorem truncated_sub (R p : ℝ) (u v : Field) :
    truncated R p u - truncated R p v = truncated R p (u-v) := by
  ext x : 1
  change localField R p u x - localField R p v x = localField R p (u-v) x
  unfold localField
  rw [← integral_sub (local_integrable R p u x) (local_integrable R p v x)]
  simp only [BoundedContinuousFunction.sub_apply, mul_sub]

def outgoing (p : ℝ) (u : Field) (x : Three) :=
  ∫ y, green p (x-y) * u y

variable {u : Field} {R : ℝ}

theorem local_eq (h : ∀ y, u y ≠ 0 → ‖y‖ < R) (p : ℝ) {S : ℝ} {x : Three}
    (hx : ‖x‖ + R ≤ S) : localField S p u x = outgoing p u x := by
  unfold localField outgoing
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    ← integral_sub_left_eq_self (fun y => green p (x-y) * u y) volume x]
  · simp only [sub_sub_cancel]
  · intro z hz
    suffices u (x-z) = 0 by rw [this, mul_zero]
    by_contra hu
    apply hz
    rw [mem_ball_zero_iff]
    have h' := norm_sub_le x (x-z)
    rw [sub_sub_cancel] at h'
    exact h'.trans_lt ((add_lt_add_right (h _ hu) _).trans_le hx)

theorem outgoing_integrable (hu : HasCompactSupport (⇑u)) (p : ℝ) (x : Three) :
    Integrable (fun y => green p (x-y) * u y) := by
  obtain ⟨R,_,h⟩ := radius hu
  have hi : Integrable (fun z => green p z * u (x-z)) := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      (local_integrable (‖x‖+R) p u x)
    intro z hz
    rw [Function.mem_support] at hz
    have h' := norm_sub_le x (x-z)
    rw [sub_sub_cancel] at h'
    exact mem_ball_zero_iff.mpr
      (h'.trans_lt (add_lt_add_right (h _ (right_ne_zero_of_mul hz)) _))
  simpa only [sub_sub_cancel] using hi.comp_sub_left x

theorem outgoing_continuous (hu : HasCompactSupport (⇑u)) (p : ℝ) :
    Continuous (outgoing p u) := by
  obtain ⟨R,_,h⟩ := radius hu
  rw [continuous_iff_continuousAt]
  intro x
  apply (local_continuous (‖x‖+1+R) p u).continuousAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith))]
    with y hy
  exact (local_eq h p (add_le_add_left (le_of_lt hy) R)).symm



end
end Theory.SchrodingerMath.Born
