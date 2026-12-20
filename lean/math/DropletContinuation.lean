import math.DropletAnalytic
import math.DiskFingerprint

/-!
# Unique continuation from an arbitrary open bulk patch

Connect the observation point to any target by a line in (x,y).
The real analytic identity principle applies on the closed segment,
which lies strictly above height zero.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : ℂ → E} {C D : ℝ} {p : Place}

theorem continue_upper (hf : Continuous f) (hg : Continuous g)
    (a : ∀ z, ‖f z‖ ≤ C) (b : ∀ z, ‖g z‖ ≤ D) (e : upper f =ᶠ[𝓝 p] upper g) :
    upper f = upper g := by
  funext q
  let v := q.1 - p.1
  let y := exp p.2
  let h := exp q.2 - y
  let line (t : ℝ) : Place := (p.1 + t • v, log (y + t*h))
  let test (k : ℂ → E) (t : ℝ) := extend k (p.1 + t • v) (y + t*h)
  have hy : 0 < y := exp_pos _
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < y + t*h := by
    change 0 < y + t * (exp q.2 - y)
    rcases ht.1.eq_or_lt with ht0|ht0
    · simpa [← ht0] using hy
    · nlinarith [mul_pos ht0 (exp_pos q.2), mul_nonneg (sub_nonneg.mpr ht.2) hy.le]
  have c : ContinuousAt line 0 := by
    unfold line
    fun_prop (disch := simpa using hy.ne')
  have t0 : Tendsto line (𝓝 0) (𝓝 p) := by
    simpa only [ContinuousAt, show line 0 = p by simp [line, y]] using c
  have h0 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < y + t*h :=
    (show Continuous (fun t : ℝ => y + t*h) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hy))
  have eq : test f =ᶠ[𝓝 0] test g := by
    filter_upwards [t0.eventually e, h0] with t ht hpos
    simpa only [upper, line, exp_log hpos] using ht
  have u : AnalyticOnNhd ℝ (test f) (Icc (0:ℝ) 1) :=
    fun t ht => Pencil.line_analytic hf a p.1 y v h t (pos t ht)
  have w : AnalyticOnNhd ℝ (test g) (Icc (0:ℝ) 1) :=
    fun t ht => Pencil.line_analytic hg b p.1 y v h t (pos t ht)
  have k := u.eqOn_of_preconnected_of_eventuallyEq w isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) eq (right_mem_Icc.mpr zero_le_one)
  simpa [test, v, h, upper] using k

theorem recover_patch (hf : Continuous f) (hg : Continuous g)
    (a : ∀ z, ‖f z‖ ≤ C) (b : ∀ z, ‖g z‖ ≤ D) (e : upper f =ᶠ[𝓝 p] upper g) :
    f = g :=
  upper_injective hf hg a b (continue_upper hf hg a b e)

end
end Theory.Droplet
