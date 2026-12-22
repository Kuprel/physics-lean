import math.PlanarRates

/-!
# The connected rank power is equivalent to coefficient cancellation

Once an unscaled cumulant has an even expansion, the U28 power of N
is earned exactly by vanishing of the coefficients below order k-1.
Even mere convergence of the rescaled quantity to a finite number
forces every one of those cancellations and hence the full expansion.
-/
namespace Theory.PlanarRates
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter Topology

variable {f c : Series} {k : ℕ} {z : ℝ}

theorem raised (k : ℕ) (f : Series) : scale (k+1) f = scale k (next f 0) := by
  funext N
  simp only [scale,next,sub_zero,Nat.mul_add,mul_one,pow_add,mul_assoc]

theorem vanishes (a : Tendsto (scale (k+1) f) atTop (𝓝 z)) :
    Tendsto f atTop (𝓝 0) := by
  have e := a.div_atTop ((tendsto_pow_atTop (by omega : 2*(k+1) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with N n
  have p : (N:ℝ) ≠ 0 := by positivity
  simp [scale,p]

theorem cancel (h : evenExpansion f c) (a : Tendsto (scale k f) atTop (𝓝 z)) :
    ∀ j < k, c j = 0 := by
  induction k generalizing f c with
  | zero => exact fun _ j => False.elim (Nat.not_lt_zero _ j)
  | succ k ih =>
    have e := tendsto_nhds_unique (leading h) (vanishes a)
    have t := (recurse.mp h).2
    rw [e] at t
    rw [raised] at a
    rintro (_|j) hj
    · exact e
    simpa [shift,Nat.add_comm 1] using ih t a j (by omega)

theorem restore (h : evenExpansion f c) (e : ∀ j < k, c j = 0) :
    evenExpansion (scale k f) (shift k c) := by
  induction k generalizing f c with
  | zero =>
    rw [show scale 0 f = f by funext; simp [scale],show shift 0 c = c by funext; simp [shift]]
    exact h
  | succ k ih =>
    have t := (recurse.mp h).2
    rw [e 0 (by omega)] at t
    have g : shift (k+1) c = shift k (shift 1 c) := by
      funext j
      simp only [shift]
      congr 1
      omega
    rw [raised,g]
    exact ih t (fun j hj => e (1+j) (by omega))

theorem normalize (h : evenExpansion f c) :
    (∃ z, Tendsto (scale k f) atTop (𝓝 z)) ↔ evenExpansion (scale k f) (shift k c) := by
  constructor
  · rintro ⟨z,a⟩
    exact restore h (cancel h a)
  intro e
  exact ⟨_,leading e⟩

theorem first_nonzero (h : evenExpansion f c) (e : ∀ j < k, c j = 0) (d : c k ≠ 0) :
    Tendsto (scale k f) atTop (𝓝 (c k)) ∧
      ¬∃ z, Tendsto (scale (k+1) f) atTop (𝓝 z) := by
  refine ⟨by simpa [shift] using leading (restore h e),?_⟩
  rintro ⟨z,a⟩
  exact d (cancel h a k (Nat.lt_succ_self _))


def bounded (f : Series) := ∃ C : ℝ, ∀ᶠ N in atTop, |f N| ≤ C

theorem of_limit (a : Tendsto f atTop (𝓝 z)) : bounded f := by
  exact ⟨|z|+1,(a.abs.eventually (gt_mem_nhds (by linarith))).mono fun _ h => h.le⟩

theorem small (a : bounded (scale (k+1) f)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,e⟩ := a
  have t := tendsto_const_nhds (x := C) |>.div_atTop
    ((tendsto_pow_atTop (by omega : 2*(k+1) ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero_norm' _ t
  filter_upwards [e,eventually_gt_atTop 0] with N u n
  rw [scale,abs_mul,abs_of_nonneg (show 0 ≤ (N:ℝ)^(2*(k+1)) by positivity)] at u
  rw [Function.comp_apply,Real.norm_eq_abs,le_div_iff₀ (by positivity),mul_comm]
  exact u

theorem bounded_cancel (h : evenExpansion f c) (a : bounded (scale k f)) :
    ∀ j < k, c j = 0 := by
  induction k generalizing f c with
  | zero => exact fun _ j => False.elim (Nat.not_lt_zero _ j)
  | succ k ih =>
    have e := tendsto_nhds_unique (leading h) (small a)
    have t := (recurse.mp h).2
    rw [e] at t
    rw [raised] at a
    rintro (_|j) hj
    · exact e
    simpa [shift,Nat.add_comm 1] using ih t a j (by omega)

theorem bounded_iff (h : evenExpansion f c) :
    bounded (scale k f) ↔ evenExpansion (scale k f) (shift k c) :=
  ⟨fun a => restore h (bounded_cancel h a),fun a => of_limit (leading a)⟩


end
end Theory.PlanarRates
