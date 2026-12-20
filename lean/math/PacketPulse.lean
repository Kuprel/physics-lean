import math.PacketFocus

/-!
# Hiding a change of curvature in a gap in the observation times

A smooth positive scalar radius b determines an isotropic force by
the Ermakov–Pinney equation. A small bump away from the launch and
the observation times keeps the force positive. The packet returns
to the same width after the bump.
-/

namespace Theory.JacobiEvolution.PacketPulse
noncomputable section
open Matrix Filter Topology Set Metric
open scoped Matrix.Norms.Operator ContDiff

def force (b : ℝ → ℝ) (t : ℝ) := ((b t ^ 3)⁻¹ - deriv (deriv b) t) / b t

variable {b : ℝ → ℝ} (smooth : ContDiff ℝ ∞ b) (pos : ∀ t, 0 < b t)

include smooth pos in
theorem force_smooth : ContDiff ℝ ∞ (fun t => force b t • (1 : Screen 2)) := by
  have d := (contDiff_infty_iff_deriv.mp smooth).2
  have a := (contDiff_infty_iff_deriv.mp d).2
  exact ((((smooth.pow 3).inv fun t => pow_ne_zero _ (pos t).ne').sub a).div smooth
    (fun t => (pos t).ne')).smul contDiff_const

def field (smooth : ContDiff ℝ ∞ b) (pos : ∀ t, 0 < b t) : Tidal 2 where
  K t := force b t • 1
  cont := (force_smooth smooth pos).continuous
  symm _ := isSymm_one.smul _

/-- Solve the three moment equations without integrating the oscillator phase. -/
theorem width {s : ℝ} (start : b s = 1) (flat : deriv b s = 0) :
    (field smooth pos).width s = fun t => b t ^ 2 • (1 : Screen 2) := by
  have db (t) := (smooth.differentiable (by simp) t).hasDerivAt
  have ddb (t) := ((contDiff_infty_iff_deriv.mp smooth).2.differentiable (by simp) t).hasDerivAt
  refine (field smooth pos).width_unique s _ (fun t => (b t * deriv b t) • 1)
    (fun t => ((deriv b t)^2 + (b t ^ 2)⁻¹) • 1)
    (by simp [start]) (by simp [flat]) (by simp [flat,start]) ?_ ?_ ?_
  · intro t
    apply (((db t).pow 2).smul_const (1 : Screen 2)).congr_deriv
    rw [transpose_smul, transpose_one, ← add_smul]
    congr 1
    ring
  · intro t
    apply (((db t).fun_mul (ddb t)).smul_const (1 : Screen 2)).congr_deriv
    simp only [field, force, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← sub_smul]
    congr 1
    have h := pos t
    field_simp
    ring
  · intro t
    have h := pos t
    have p := ((ddb t).pow 2).fun_add (((db t).pow 2).inv (pow_ne_zero _ h.ne'))
    apply (p.smul_const (1 : Screen 2)).congr_deriv
    simp only [field, force, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm,
      one_mul, smul_smul, ← neg_smul, ← sub_smul, Pi.pow_apply]
    congr 1
    field_simp
    ring

include pos in
theorem positive (small : ∀ t, b t ≤ 2) (slow : ∀ t, deriv (deriv b) t < 1/8) (t : ℝ) :
    0 < force b t := by
  have h : b t ^ 3 ≤ 8 := by
    exact (pow_le_pow_left₀ (pos t).le (small t) 3).trans_eq (by norm_num)
  apply div_pos _ (pos t)
  apply sub_pos.mpr
  exact (slow t).trans_le (by
    rw [one_div]
    exact (inv_le_inv₀ (by norm_num) (pow_pos (pos t) 3)).mpr h)

/-- Force and width depend only on the radius near the time of interest. -/
theorem force_constant {x c : ℝ} (h : b =ᶠ[𝓝 x] fun _ => c) :
    force b x = (c ^ 3)⁻¹ / c := by
  rw [force, h.deriv.deriv_eq, h.eq_of_nhds]
  simp

private theorem radius (s : ℝ) {T : Set ℝ} (miss : ¬ Dense T) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, 0 < b t) ∧ (∀ t, b t ≤ 2) ∧
      (∀ t, deriv (deriv b) t < 1/8) ∧
      (∀ t ∈ insert s T, b =ᶠ[𝓝 t] fun _ => 1) ∧ ∃ t, 1 < b t := by
  obtain ⟨y,hy⟩ := not_forall.mp miss
  obtain ⟨x,hx,ht⟩ := (dense_compl_singleton s).exists_mem_open isClosed_closure.isOpen_compl
    (show ((closure T)ᶜ).Nonempty from ⟨y,hy⟩)
  have o : IsOpen (({s} : Set ℝ)ᶜ ∩ (closure T)ᶜ) :=
    isOpen_compl_singleton.inter isClosed_closure.isOpen_compl
  obtain ⟨r,hr,sub⟩ := isOpen_iff.mp o x ⟨hx,ht⟩
  let f : ContDiffBump x := ⟨r/4, r/2, by positivity, by linarith⟩
  have hf : ContDiff ℝ ∞ (⇑f) := f.contDiff
  have df := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨C,bound⟩ := f.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp df).2.continuous
  have hc : 0 ≤ C := (norm_nonneg _).trans (bound x)
  let a := (8 * (C + 1))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have small : a < 1 := by unfold a; field_simp; linarith
  have slow : a * C < 1/8 := by unfold a; field_simp; linarith
  let b := fun u => 1 + a * f u
  refine ⟨b,contDiff_const.add (contDiff_const.mul hf), ?_, ?_, ?_, ?_, x, ?_⟩
  · exact fun t => add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha.le f.nonneg)
  · intro t
    unfold b
    linarith [mul_le_mul_of_nonneg_left (f.le_one (x := t)) ha.le]
  · intro t
    have e : deriv b = fun u => a * deriv f u := by
      funext u
      exact (((hf.differentiable (by simp) u).hasDerivAt.const_mul a).const_add 1).deriv
    rw [e, ((df.differentiable (by simp) t).hasDerivAt.const_mul a).deriv]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bound t)) ha.le) slow
  · intro t h
    have far : r ≤ dist t x := by
      by_contra! close
      obtain ⟨a₁,a₂⟩ := sub (mem_ball.mpr close)
      rcases h with rfl | mem
      · exact a₁ rfl
      · exact a₂ (subset_closure mem)
    have far' : r / 2 < dist t x := by linarith
    filter_upwards [(continuous_id.dist (continuous_const (y := x))).continuousAt.eventually
      (lt_mem_nhds far')] with u hu
    simp [b, f.zero_of_le_dist (x := u) hu.le]
  · have fx : f x = 1 := f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)
    simpa [b,fx] using ha

theorem hidden (s : ℝ) {T : Set ℝ} (miss : ¬ Dense T) :
    ∃ F : Tidal 2, ContDiff ℝ ∞ F.K ∧ (∀ t, (F.K t).PosDef) ∧ F ≠ oscillator ∧
      ∀ t ∈ T, F.K t = 1 ∧ F.width s t = 1 := by
  obtain ⟨b,smooth,pos,small,slow,h,u,hu⟩ := radius s miss
  have hi := h s (mem_insert _ _)
  have start : deriv b s = 0 := hi.deriv_eq.trans (deriv_const _ _)
  have w := width smooth pos hi.eq_of_nhds start
  refine ⟨field smooth pos,force_smooth smooth pos,
    fun t => PosDef.one.smul (positive pos small slow t),?_,?_⟩
  · intro e
    have z := congrFun w u
    rw [e, oscillator_width] at z
    have a := congrArg (fun M : Screen 2 => M 0 0) z
    simp at a
    nlinarith
  · intro t ht
    have ht' := h t (mem_insert_of_mem _ ht)
    rw [w]
    simp [field,force_constant ht',ht'.eq_of_nhds]

end
end Theory.JacobiEvolution.PacketPulse
