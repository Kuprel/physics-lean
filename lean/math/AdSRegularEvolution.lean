import math.AdSRegularInitial
import math.UnsolvedTargets

/-!
# From the regular Einstein–scalar system to the evolution of U32

`UnsolvedTargets.AdSDynamics.Evolution` states the spherically symmetric Einstein equations with a
real massless scalar in five spacetime dimensions in the compact radial coordinate `x`.
`AdSRegularSystem` states the same equations in the variable `y = sin² x`, where every coefficient
is a polynomial. This file passes from the second form back to the first.

Let `F` solve the regular system on a box `|t| < τ`, `|y| < r` with `τ > 0` and `r > 1`, and let
`θ` be a smooth map of the time axis into `(-τ, τ)`. The fields

  `A(t, x) = F.A(θ t, sin² x)`, `δ(t, x) = F.δ(θ t, sin² x)`, `ψ(t, x) = F.Ψ(θ t, sin² x)`,
  `velocity(t, x) = cos⁴ x · F.X(θ t, sin² x)`

are smooth on the whole plane and even in `x`. They solve the system of U32 for `0 ≤ t ≤ T` when
`θ` is the identity near every point of `[0, T]` (`evolution_solves`). The map `θ` is only there
because the target asks for fields that are smooth on the whole plane, while `F` lives on a box;
`exists_cutoff` gives a `θ` that is the identity on `[-τ/2, τ/2]`.

Main results, for data `Ψ(0, y) = c`, `X(0, y) = 0` on `0 ≤ y ≤ 1` with `|c| ≤ ε`:

* `evolution_of_solves`: if `A(0, y) ≥ 99/100` on `[0, 1]` and `A(0, y) < 1` at one point of
  `(0, 1)`, there are `T > 0` and an evolution that solves the system up to time `T`, has data of
  size `ε` in the derivatives of order at most `k`, and has `A(T, x) < 1` at some `x` in
  `(0, π/2)`;
* `evolution_of_data`: the same, with `c ≠ 0` in place of the point where `A(0, y) < 1`
  (by `lt_one_of_data`);
* `evolution_of_small_data`: the same, with `c ≠ 0` and `|c| ≤ 1/20` in place of both hypotheses
  on `A` (by `one_sub_le_of_data`);
* `exists_evolution_of_family`: if the regular system has such a solution for every constant `c`
  with `0 < c ≤ c₀`, the conclusion holds for every `k` and every `ε > 0`.

What is not proved here: that the regular system has a solution with these data. That is the
Cauchy–Kovalevskaya step, which belongs to other modules. The conclusion `A(T, x) < 1` says only
that the solution is not the vacuum at time `T`. It is far from the concentration `A(T, x) < ε`
that U32 asks for.
-/
namespace Theory.AdSRegular
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open Fields (box)
open UnsolvedTargets.AdSDynamics (Evolution radial temporal)

/-! ## The time cutoff and the pulled-back fields -/

/-- A smooth map of the time axis into `(-τ, τ)` that is the identity on `[-τ/2, τ/2]`. -/
theorem exists_cutoff {τ : ℝ} (hτ : 0 < τ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t, θ t ∈ Ioo (-τ) τ) ∧
      ∀ t, |t| ≤ τ / 2 → θ t = t := by
  obtain ⟨b, hin, hout⟩ : ∃ b : ContDiffBump (0 : ℝ), b.rIn = τ / 2 ∧ b.rOut = 3 * τ / 4 :=
    ⟨⟨τ / 2, 3 * τ / 4, by linarith, by linarith⟩, rfl, rfl⟩
  refine ⟨fun t => t * b t, contDiff_id.mul b.contDiff, fun t => ?_, fun t ht => ?_⟩
  · have hb0 : 0 ≤ b t := b.nonneg
    have hb1 : b t ≤ 1 := b.le_one
    by_cases hlt : |t| < 3 * τ / 4
    · have h1 : |t * b t| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg hb0]
        exact mul_le_of_le_one_right (abs_nonneg t) hb1
      have h2 : |t * b t| < τ := by linarith
      exact abs_lt.1 h2
    · have hz : b t = 0 := by
        apply b.zero_of_le_dist
        rw [hout, Real.dist_eq, sub_zero]
        exact not_lt.1 hlt
      show t * b t ∈ Ioo (-τ) τ
      rw [hz, mul_zero]
      exact ⟨by linarith, hτ⟩
  · have ho : b t = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, hin, Real.dist_eq, sub_zero]
      exact ht
    show t * b t = t
    rw [ho, mul_one]

/-- A smooth field on the box, pulled back along `(t, x) ↦ (θ t, sin² x)`, is smooth on the
plane. -/
theorem contDiff_pull {f : Field} {τ r : ℝ} {θ : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)) (hr : 1 < r) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hm : ∀ t, θ t ∈ Ioo (-τ) τ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => f (θ z.1, Real.sin z.2 ^ 2)) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => θ z.1) := hθ.comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => Real.sin z.2 ^ 2) :=
    (Real.contDiff_sin.comp contDiff_snd).pow 2
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => (θ z.1, Real.sin z.2 ^ 2)) := h1.prodMk h2
  exact hf.comp_contDiff hmap fun z => mem_box.2 ⟨hm z.1, sin_sq_mem hr z.2⟩

/-- The evolution in the coordinate `x` built from a solution `F` of the regular system and a
smooth map `θ` of the time axis into `(-τ, τ)`. The fields are read at time `θ t` and at
`y = sin² x`, and the velocity is `cos⁴ x · X`. The hypotheses are only used for smoothness. -/
def evolution (F : Fields) {τ r : ℝ} (θ : ℝ → ℝ) (h : F.Solves τ r) (hr : 1 < r)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hm : ∀ t, θ t ∈ Ioo (-τ) τ) : Evolution where
  A := fun z => F.A (θ z.1, Real.sin z.2 ^ 2)
  δ := fun z => F.δ (θ z.1, Real.sin z.2 ^ 2)
  ψ := fun z => F.Ψ (θ z.1, Real.sin z.2 ^ 2)
  velocity := fun z => Real.cos z.2 ^ 4 * F.X (θ z.1, Real.sin z.2 ^ 2)
  smooth := by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact contDiff_pull h.smooth_A hr hθ hm
    rcases List.mem_cons.1 hf with rfl | hf
    · exact contDiff_pull h.smooth_δ hr hθ hm
    rcases List.mem_cons.1 hf with rfl | hf
    · exact contDiff_pull h.smooth_Ψ hr hθ hm
    rcases List.mem_cons.1 hf with rfl | hf
    · have hc : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => Real.cos z.2 ^ 4) :=
        (Real.contDiff_cos.comp contDiff_snd).pow 4
      exact hc.mul (contDiff_pull h.smooth_X hr hθ hm)
    · exact absurd hf List.not_mem_nil

/-! ## Algebra and calculus that do not mention the evolution -/

/-- `tan³ x cos³ x = sin³ x` where `cos x ≠ 0`. -/
theorem tan_cube_mul_cos_cube {x : ℝ} (hc : Real.cos x ≠ 0) :
    Real.tan x ^ 3 * Real.cos x ^ 3 = Real.sin x ^ 3 := by
  rw [← mul_pow, Real.tan_mul_cos hc]

/-- The energy density in the coordinate `x` equals the energy density in `y = sin² x`. -/
theorem energy_algebra {s c g X : ℝ} (hcs : c ^ 2 = 1 - s ^ 2) :
    (2 * s * c ^ 3 * g) ^ 2 + (c ^ 4 * X) ^ 2 =
      (1 - s ^ 2) ^ 3 * (4 * s ^ 2 * g ^ 2 + (1 - s ^ 2) * X ^ 2) := by
  rw [← hcs]
  ring

/-- The constraint equation in `y`, times `2 / (sin x cos x)`, is the constraint equation
in `x`. -/
theorem constraint_algebra {s c a a' e : ℝ} (hs : s ≠ 0) (hc : c ≠ 0)
    (hcs : c ^ 2 = 1 - s ^ 2)
    (h3 : s ^ 2 * (1 - s ^ 2) * a' = (1 + s ^ 2) * (1 - a) - s ^ 2 * (1 - s ^ 2) * a * e / 2) :
    a' * (2 * s * c) = (2 + 2 * s ^ 2) / (s * c) * (1 - a) - s * c * a * e := by
  have hsc : s * c ≠ 0 := mul_ne_zero hs hc
  have hd : (2 + 2 * s ^ 2) / (s * c) * (s * c) = 2 + 2 * s ^ 2 := div_mul_cancel₀ _ hsc
  apply mul_right_cancel₀ hsc
  linear_combination (2 : ℝ) * h3 + (2 * s ^ 2 * a' + s ^ 2 * a * e) * hcs - (1 - a) * hd

/-- Where `θ` is the identity near `t`, the time derivative of a pulled-back field is the time
derivative of the field. No differentiability is needed. -/
theorem deriv_time (f : Field) {θ : ℝ → ℝ} {t : ℝ} (hid : ∀ᶠ u in 𝓝 t, θ u = u) (c y : ℝ) :
    deriv (fun u => c * f (θ u, y)) t = c * dt f (θ t) y := by
  have hθt : θ t = t := hid.self_of_nhds
  have hev : (fun u => c * f (θ u, y)) =ᶠ[𝓝 t] fun u => c * f (u, y) := by
    filter_upwards [hid] with u hu
    rw [hu]
  rw [hev.deriv_eq, hθt, deriv_const_mul_field]
  rfl

/-! ## The evolution, field by field -/

section construction
variable {F : Fields} {τ r : ℝ} {θ : ℝ → ℝ} (h : F.Solves τ r) (hr : 1 < r)
  (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hm : ∀ t, θ t ∈ Ioo (-τ) τ)

/-- The metric function `A` of the evolution. -/
theorem evolution_A (t x : ℝ) :
    (evolution F θ h hr hθ hm).A (t, x) = F.A (θ t, Real.sin x ^ 2) := rfl

/-- The metric function `δ` of the evolution. -/
theorem evolution_δ (t x : ℝ) :
    (evolution F θ h hr hθ hm).δ (t, x) = F.δ (θ t, Real.sin x ^ 2) := rfl

/-- The rescaled scalar of the evolution. -/
theorem evolution_ψ (t x : ℝ) :
    (evolution F θ h hr hθ hm).ψ (t, x) = F.Ψ (θ t, Real.sin x ^ 2) := rfl

/-- The velocity of the evolution. -/
theorem evolution_velocity (t x : ℝ) :
    (evolution F θ h hr hθ hm).velocity (t, x) =
      Real.cos x ^ 4 * F.X (θ t, Real.sin x ^ 2) := rfl

/-- The speed of the evolution. -/
theorem evolution_speed (t x : ℝ) :
    (evolution F θ h hr hθ hm).speed (t, x) =
      F.A (θ t, Real.sin x ^ 2) * Real.exp (-F.δ (θ t, Real.sin x ^ 2)) := rfl

/-- The radial derivative of the scalar is `2 sin x cos³ x · g`. -/
theorem radial_phi (t x : ℝ) :
    radial (evolution F θ h hr hθ hm).phi t x =
      2 * Real.sin x * Real.cos x ^ 3 * F.g (θ t, Real.sin x ^ 2) := by
  have hΨ : HasDerivAt (fun u => F.Ψ (θ t, Real.sin u ^ 2))
      (dy F.Ψ (θ t) (Real.sin x ^ 2) * (2 * Real.sin x * Real.cos x)) x :=
    hasDerivAt_comp_sin_sq h.smooth_Ψ hr (hm t) x
  have hc : HasDerivAt (fun u => Real.cos u ^ 4) (4 * Real.cos x ^ 3 * -Real.sin x) x :=
    hasDerivAt_pow_four (Real.hasDerivAt_cos x)
  have hp : HasDerivAt (fun u => Real.cos u ^ 4 * F.Ψ (θ t, Real.sin u ^ 2))
      (4 * Real.cos x ^ 3 * -Real.sin x * F.Ψ (θ t, Real.sin x ^ 2) +
        Real.cos x ^ 4 * (dy F.Ψ (θ t) (Real.sin x ^ 2) * (2 * Real.sin x * Real.cos x))) x :=
    hc.mul hΨ
  have e : radial (evolution F θ h hr hθ hm).phi t x =
      4 * Real.cos x ^ 3 * -Real.sin x * F.Ψ (θ t, Real.sin x ^ 2) +
        Real.cos x ^ 4 * (dy F.Ψ (θ t) (Real.sin x ^ 2) * (2 * Real.sin x * Real.cos x)) :=
    hp.deriv
  rw [e, Fields.g_apply]
  linear_combination (2 * Real.sin x * Real.cos x ^ 3 * dy F.Ψ (θ t) (Real.sin x ^ 2)) *
    Real.cos_sq' x

/-- The radial derivative of `A`. -/
theorem radial_A (t x : ℝ) :
    radial (evolution F θ h hr hθ hm).A t x =
      dy F.A (θ t) (Real.sin x ^ 2) * (2 * Real.sin x * Real.cos x) :=
  (hasDerivAt_comp_sin_sq h.smooth_A hr (hm t) x).deriv

/-- The radial derivative of `δ`. -/
theorem radial_δ (t x : ℝ) :
    radial (evolution F θ h hr hθ hm).δ t x =
      dy F.δ (θ t) (Real.sin x ^ 2) * (2 * Real.sin x * Real.cos x) :=
  (hasDerivAt_comp_sin_sq h.smooth_δ hr (hm t) x).deriv

/-- Near a point with `cos x ≠ 0` the flux of the target is `2 sin⁴ x` times the flux of the
regular system, which gives its radial derivative. -/
theorem radial_flux (t : ℝ) {x : ℝ} (hc : Real.cos x ≠ 0) :
    radial (evolution F θ h hr hθ hm).flux t x =
      Real.sin x ^ 3 * Real.cos x * (8 * F.flux (θ t, Real.sin x ^ 2) +
        4 * Real.sin x ^ 2 * dy F.flux (θ t) (Real.sin x ^ 2)) := by
  have hev : (fun u => (evolution F θ h hr hθ hm).flux (t, u)) =ᶠ[𝓝 x]
      fun u => 2 * Real.sin u ^ 4 * F.flux (θ t, Real.sin u ^ 2) := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hc] with u hu
    have e1 : (evolution F θ h hr hθ hm).flux (t, u) =
        Real.tan u ^ 3 * (evolution F θ h hr hθ hm).speed (t, u) *
          radial (evolution F θ h hr hθ hm).phi t u := rfl
    rw [e1, radial_phi, evolution_speed, Fields.flux_apply, Fields.speed_apply]
    linear_combination (2 * Real.sin u * (F.A (θ t, Real.sin u ^ 2) *
      Real.exp (-F.δ (θ t, Real.sin u ^ 2))) * F.g (θ t, Real.sin u ^ 2)) *
      tan_cube_mul_cos_cube hu
  have h4 : HasDerivAt (fun u => Real.sin u ^ 4) (4 * Real.sin x ^ 3 * Real.cos x) x :=
    hasDerivAt_pow_four (Real.hasDerivAt_sin x)
  have hF : HasDerivAt (fun u => F.flux (θ t, Real.sin u ^ 2))
      (dy F.flux (θ t) (Real.sin x ^ 2) * (2 * Real.sin x * Real.cos x)) x :=
    hasDerivAt_of_sin_sq x (h.hasDerivAt_flux (hm t) (sin_sq_mem hr x))
  have hp : HasDerivAt (fun u => 2 * Real.sin u ^ 4 * F.flux (θ t, Real.sin u ^ 2))
      (2 * (4 * Real.sin x ^ 3 * Real.cos x) * F.flux (θ t, Real.sin x ^ 2) +
        2 * Real.sin x ^ 4 * (dy F.flux (θ t) (Real.sin x ^ 2) *
          (2 * Real.sin x * Real.cos x))) x := (h4.const_mul 2).mul hF
  have e : radial (evolution F θ h hr hθ hm).flux t x =
      2 * (4 * Real.sin x ^ 3 * Real.cos x) * F.flux (θ t, Real.sin x ^ 2) +
        2 * Real.sin x ^ 4 * (dy F.flux (θ t) (Real.sin x ^ 2) *
          (2 * Real.sin x * Real.cos x)) := hev.deriv_eq.trans hp.deriv
  rw [e]
  ring

/-- The time derivative of the scalar, where `θ` is the identity near `t`. -/
theorem temporal_phi {t : ℝ} (hid : ∀ᶠ u in 𝓝 t, θ u = u) (x : ℝ) :
    temporal (evolution F θ h hr hθ hm).phi t x =
      Real.cos x ^ 4 * dt F.Ψ (θ t) (Real.sin x ^ 2) :=
  deriv_time F.Ψ hid (Real.cos x ^ 4) (Real.sin x ^ 2)

/-- The time derivative of the velocity, where `θ` is the identity near `t`. -/
theorem temporal_velocity {t : ℝ} (hid : ∀ᶠ u in 𝓝 t, θ u = u) (x : ℝ) :
    temporal (evolution F θ h hr hθ hm).velocity t x =
      Real.cos x ^ 4 * dt F.X (θ t) (Real.sin x ^ 2) :=
  deriv_time F.X hid (Real.cos x ^ 4) (Real.sin x ^ 2)

/-! ## The system of U32 -/

/-- **The evolution solves the system of U32** up to any time `T` such that `θ` is the identity
near every point of `[0, T]`. The boundary conditions, the positivity of `A`, the evenness in `x`
and the two radial equations hold at every time; only the two evolution equations use `θ`. -/
theorem evolution_solves {T : ℝ} (hid : ∀ t ∈ Icc (0 : ℝ) T, ∀ᶠ u in 𝓝 t, θ u = u) :
    (evolution F θ h hr hθ hm).solves T := by
  intro t ht
  have hcen := h.centre (θ t) (hm t)
  have z0 : Real.sin 0 ^ 2 = 0 := by rw [Real.sin_zero, zero_pow two_ne_zero]
  have z1 : Real.sin (Real.pi / 2) ^ 2 = 1 := by rw [Real.sin_pi_div_two, one_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [evolution_δ, z0]
    exact hcen.1
  · rw [evolution_A, z0]
    exact hcen.2.1
  · rw [evolution_A, z1]
    exact hcen.2.2
  · intro x _
    refine ⟨?_, ?_⟩
    · rw [evolution_A]
      exact h.positive (θ t) (hm t) _ ⟨sq_nonneg _, Real.sin_sq_le_one x⟩
    · intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · rw [evolution_A, evolution_A, Real.sin_neg, neg_sq]
      rcases List.mem_cons.1 hf with rfl | hf
      · rw [evolution_δ, evolution_δ, Real.sin_neg, neg_sq]
      rcases List.mem_cons.1 hf with rfl | hf
      · rw [evolution_ψ, evolution_ψ, Real.sin_neg, neg_sq]
      rcases List.mem_cons.1 hf with rfl | hf
      · rw [evolution_velocity, evolution_velocity, Real.sin_neg, Real.cos_neg, neg_sq]
      · exact absurd hf List.not_mem_nil
  · intro x hx
    have hxs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hxc : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hcs : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
    have hy : Real.sin x ^ 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨pow_pos hxs 2, by linarith [pow_pos hxc 2]⟩
    obtain ⟨e1, e2, e3, e4⟩ := h.evolve (θ t) (hm t) (Real.sin x ^ 2) hy
    have he : radial (evolution F θ h hr hθ hm).phi t x ^ 2 +
        (evolution F θ h hr hθ hm).velocity (t, x) ^ 2 = F.energy (θ t, Real.sin x ^ 2) := by
      rw [radial_phi, evolution_velocity, Fields.energy_apply]
      exact energy_algebra hcs
    show _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [temporal_phi h hr hθ hm (hid t ht), e1, evolution_speed, evolution_velocity,
        Fields.speed_apply]
      ring
    · rw [temporal_velocity h hr hθ hm (hid t ht), e2, radial_flux h hr hθ hm t hxc.ne']
      linear_combination (Real.cos x * (8 * F.flux (θ t, Real.sin x ^ 2) +
        4 * Real.sin x ^ 2 * dy F.flux (θ t) (Real.sin x ^ 2))) * tan_cube_mul_cos_cube hxc.ne'
    · rw [he, radial_A, evolution_A]
      exact constraint_algebra hxs.ne' hxc.ne' hcs e3
    · rw [he, radial_δ, e4]
      ring

/-- With the data `Ψ(0, y) = c`, `X(0, y) = 0`, `|c| ≤ ε` and `A(0, y) ≥ 99/100`, and with
`θ 0 = 0`, the evolution has small data: the scalar at time zero is the constant `c` and the
velocity at time zero is zero, so every derivative in `x` of positive order vanishes. -/
theorem evolution_small {c ε : ℝ} (hθ0 : θ 0 = 0) (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c)
    (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0) (hc : |c| ≤ ε)
    (hA : ∀ y ∈ Icc (0 : ℝ) 1, 99 / 100 ≤ F.A (0, y)) (k : ℕ) :
    (evolution F θ h hr hθ hm).small k ε := by
  have hmem : ∀ u : ℝ, Real.sin u ^ 2 ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sq_nonneg _, Real.sin_sq_le_one u⟩
  have hψ : (fun y => (evolution F θ h hr hθ hm).ψ (0, y)) = fun _ => c := by
    funext u
    rw [evolution_ψ, hθ0]
    exact hΨ _ (hmem u)
  have hv : (fun y => (evolution F θ h hr hθ hm).velocity (0, y)) = fun _ => 0 := by
    funext u
    rw [evolution_velocity, hθ0, hX _ (hmem u), mul_zero]
  intro x _
  refine ⟨?_, ?_⟩
  · rw [evolution_A, hθ0]
    exact hA _ (hmem x)
  · intro i _
    rw [hψ, hv, iteratedDeriv_const, iteratedDeriv_const]
    split_ifs
    · rw [abs_zero, add_zero]
      exact hc
    · rw [abs_zero, add_zero]
      exact (abs_nonneg c).trans hc

end construction

/-! ## The main results -/

/-- **From the regular system to the evolution of U32.** Let `F` solve the regular system on a
box `|t| < τ`, `|y| < r` with `τ > 0` and `r > 1`, with data `Ψ(0, y) = c` and `X(0, y) = 0` on
`[0, 1]`, where `|c| ≤ ε`. If `A(0, y) ≥ 99/100` on `[0, 1]` and `A(0, y) < 1` at one point of
`(0, 1)`, then there are a time `T > 0` and an evolution in the coordinate `x` that solves the
system of U32 up to `T`, has data of size `ε` in the derivatives of order at most `k`, and has
`A(T, x) < 1` at some `x` in `(0, π/2)`. -/
theorem evolution_of_solves (F : Fields) {τ r c ε : ℝ} (hτ : 0 < τ) (hr : 1 < r)
    (h : F.Solves τ r) (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c)
    (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0) (hc : |c| ≤ ε)
    (hA : ∀ y ∈ Icc (0 : ℝ) 1, 99 / 100 ≤ F.A (0, y))
    (hne : ∃ y ∈ Ioo (0 : ℝ) 1, F.A (0, y) < 1) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 := by
  obtain ⟨θ, hθ, hm, hθid⟩ := exists_cutoff hτ
  obtain ⟨y₀, hy₀, hlt⟩ := hne
  have h0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨by linarith, hτ⟩
  have hy₀' : y₀ ∈ Ioo (-r) r := ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have hcont : ContinuousAt (fun u => F.A (u, y₀)) 0 := continuousAt_time h.smooth_A h0 hy₀'
  obtain ⟨η, hη, hball⟩ :=
    Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (Iio_mem_nhds hlt))
  obtain ⟨T, hT0, hT1, hT2⟩ : ∃ T : ℝ, 0 < T ∧ T ≤ τ / 4 ∧ T < η :=
    ⟨min (τ / 4) (η / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have hθT : θ T = T := hθid T (by rw [abs_of_pos hT0]; linarith)
  have hθ0 : θ 0 = 0 := hθid 0 (by rw [abs_zero]; linarith)
  have hid : ∀ t ∈ Icc (0 : ℝ) T, ∀ᶠ u in 𝓝 t, θ u = u := by
    intro t ht
    have hmem : Ioo (-(τ / 2)) (τ / 2) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    filter_upwards [hmem] with u hu
    exact hθid u (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
  have hs0 : 0 < Real.sqrt y₀ := Real.sqrt_pos.2 hy₀.1
  have hs1 : Real.sqrt y₀ < 1 := (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hy₀.2)
  have hTball : T ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hT0]
    exact hT2
  have hAT : F.A (T, y₀) < 1 := hball hTball
  refine ⟨T, hT0, evolution F θ h hr hθ hm, evolution_solves h hr hθ hm hid,
    evolution_small h hr hθ hm hθ0 hΨ hX hc hA k, Real.arcsin (Real.sqrt y₀),
    ⟨Real.arcsin_pos.2 hs0, Real.arcsin_lt_pi_div_two.2 hs1⟩, ?_⟩
  rw [evolution_A, hθT, Real.sin_arcsin (by linarith) hs1.le, Real.sq_sqrt hy₀.1.le]
  exact hAT

/-- **The evolution of the lowest mode.** The statement of `evolution_of_solves` with the
hypothesis `c ≠ 0` in place of a point where `A(0, y) < 1`: the constraint equation forces
`A(0, y) < 1` on `(0, 1)` as soon as the constant `c` is not zero. -/
theorem evolution_of_data (F : Fields) {τ r c ε : ℝ} (hτ : 0 < τ) (hr : 1 < r)
    (h : F.Solves τ r) (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c)
    (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0) (hc : |c| ≤ ε)
    (hA : ∀ y ∈ Icc (0 : ℝ) 1, 99 / 100 ≤ F.A (0, y)) (hc0 : c ≠ 0) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 :=
  evolution_of_solves F hτ hr h hΨ hX hc hA
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      lt_one_of_data F hτ hr h hΨ hX hc0 _ ⟨by norm_num, by norm_num⟩⟩ k

/-- **The evolution of the lowest mode, with no hypothesis on `A`.** If `c ≠ 0` and
`|c| ≤ 1/20`, the constraint equation gives `99/100 ≤ A(0, y) ≤ 1` by itself, so the only
hypotheses are that `F` solves the regular system and has the data `Ψ(0, y) = c`, `X(0, y) = 0`
with `|c| ≤ ε`. -/
theorem evolution_of_small_data (F : Fields) {τ r c ε : ℝ} (hτ : 0 < τ) (hr : 1 < r)
    (h : F.Solves τ r) (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c)
    (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0) (hc : |c| ≤ ε) (hc0 : c ≠ 0)
    (hc1 : |c| ≤ 1 / 20) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 := by
  have hb := abs_le.1 hc1
  have hprod : 0 ≤ (1 / 20 - c) * (c + 1 / 20) :=
    mul_nonneg (by linarith [hb.2]) (by linarith [hb.1])
  refine evolution_of_data F hτ hr h hΨ hX hc (fun y hy => ?_) hc0 k
  have hlow := one_sub_le_of_data F hτ hr h hΨ hX y hy
  linarith

/-- **Assembly from a family of solutions.** Suppose that for every constant `c` with
`0 < c ≤ c₀` the regular system has a solution on some box `|t| < τ`, `|y| < r` with `τ > 0` and
`r > 1` and with the data `Ψ(0, y) = c`, `X(0, y) = 0`. Then for every `k` and every `ε > 0` the
system of U32 has an evolution that solves it up to a positive time `T`, has data of size `ε` in
the derivatives of order at most `k`, and has `A(T, x) < 1` at some `x` in `(0, π/2)`. -/
theorem exists_evolution_of_family {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfam : ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ F : Fields, ∃ τ r : ℝ, 0 < τ ∧ 1 < r ∧ F.Solves τ r ∧
      (∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) ∧ ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 := by
  obtain ⟨c, hc0, hc1, hc2, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ c ≤ ε ∧ c ≤ 1 / 20 :=
    ⟨min c₀ (min ε (1 / 20)), lt_min hc₀ (lt_min hε (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨F, τ, r, hτ, hr, h, hΨ, hX⟩ := hfam c hc0 hc1
  have habs : |c| = c := abs_of_pos hc0
  exact evolution_of_small_data F hτ hr h hΨ hX (habs.le.trans hc2) hc0.ne'
    (habs.le.trans hc3) k

end
end Theory.AdSRegular
