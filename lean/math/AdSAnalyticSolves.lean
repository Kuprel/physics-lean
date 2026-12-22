import math.AdSAnalyticCalculus
import math.AdSSeriesSolution
import math.AdSRegularEvolution

/-!
# From a convergent formal solution to a solution of the regular Einstein–scalar system

`AdSSeriesSolution` constructs formal power series `psi c`, `chi c` in `t` and `y` that solve the
regular form of the spherical Einstein–scalar system of U32 as identities between formal series.
This file turns those identities into equations between functions, under two explicit
hypotheses that are supplied elsewhere:

* `EvalCalculus τ r`: the calculus of sums of convergent double series on the box `|t| < τ`,
  `|y| < r` (see `AdSAnalyticCalculus`);
* convergence on that box of the six series `psi c`, `chi c`, `A`, `δ`, `P = e^{-δ}` and the mass
  `Mm`, together with a geometric bound `|coeff (1 - A)| ≤ (1/400) bᵐ (1/2)ⁿ` with `b τ ≤ 1/2`.

Under these hypotheses:

* `solves_of_formal`: for any formal series `Ψ χ` that satisfy the two formal evolution equations,
  whose six series converge, and whose `A` has sum at least `99/100` on `0 ≤ y ≤ 1`, the sums
  `fields Ψ χ` solve the regular system `Theory.AdSRegular.Fields.Solves τ r`;
* `solves_of_converges`: the sums `F c` of the formal solution with the data `Ψ = c`, `X = 0`
  solve the regular system, have these data on `0 ≤ y ≤ 1`, and have `A ≥ 99/100` there;
* `exists_evolution_of_converges`: with `r = 2`, `c ≠ 0` and `|c| ≤ ε` this gives an evolution in
  the sense of `UnsolvedTargets.AdSDynamics` that solves the system of U32 up to a positive time,
  has data of size `ε`, and has `A < 1` somewhere at the final time.

The step from the formal `P` to the function `e^{-δ}` is the uniqueness of the solution of a linear
ordinary differential equation in `y` (`mul_exp_eq_one`).

Everything here is conditional. This file does not prove `EvalCalculus τ r` for any box, and it
does not prove that any of the series converges. The unconditional statements need both and are
not stated here. The conclusion `A < 1` at the final time only says that the solution is not the
vacuum. It is far from the concentration that U32 asks for.
-/
namespace Theory.AdSAnalytic
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open Theory.DoubleSeries

/-! ## The fields -/

/-- The four fields of the regular system, as the sums of the formal series `Ψ`, `χ` and of the
metric series `A`, `δ` built from them. -/
def fields (Ψ χ : Formal) : AdSRegular.Fields where
  Ψ := eval Ψ
  X := eval χ
  A := eval (AdSSeries.A Ψ χ)
  δ := eval (AdSSeries.δ Ψ χ)

/-- The fields of the formal solution with the data `Ψ = c`, `X = 0` at `t = 0`. -/
def F (c : ℝ) : AdSRegular.Fields := fields (AdSSeries.psi c) (AdSSeries.chi c)

/-- Convergence on the box `|t| < τ`, `|y| < r` of the six series that the assembly evaluates:
`Ψ`, `χ`, the metric series `A` and `δ`, the formal exponential `P = e^{-δ}` and the mass `Mm`. -/
structure ConvergesAll (Ψ χ : Formal) (τ r : ℝ) : Prop where
  psi : Converges Ψ τ r
  chi : Converges χ τ r
  metric : Converges (AdSSeries.A Ψ χ) τ r
  delta : Converges (AdSSeries.δ Ψ χ) τ r
  expo : Converges (AdSSeries.P Ψ χ) τ r
  mass : Converges (AdSSeries.Mm Ψ χ) τ r

variable {Ψ χ : Formal} {τ r t y : ℝ}

/-! ## Convergence and sums of the derived series -/

theorem conv_g (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) :
    Converges (AdSSeries.g Ψ) τ r := by
  unfold AdSSeries.g
  exact cal.conv_sub (cal.conv_mul _ _ (cal.conv_sub cal.conv_one cal.conv_Y)
    (cal.conv_dy _ h.psi)) (cal.conv_mul _ _ cal.conv_two h.psi)

theorem conv_e (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) :
    Converges (AdSSeries.e Ψ χ) τ r := by
  unfold AdSSeries.e AdSSeries.quad
  exact cal.conv_mul _ _ (cal.conv_pow (cal.conv_sub cal.conv_one cal.conv_Y) 3)
    (cal.conv_add _ _
      (cal.conv_mul _ _ (cal.conv_mul _ _ cal.conv_four cal.conv_Y)
        (cal.conv_pow (conv_g cal h) 2))
      (cal.conv_mul _ _ (cal.conv_sub cal.conv_one cal.conv_Y) (cal.conv_pow h.chi 2)))

theorem conv_a (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) :
    Converges (AdSSeries.a Ψ χ) τ r := by
  rw [AdSSeries.a_eq_A_mul_P]
  exact cal.conv_mul _ _ h.metric h.expo

theorem conv_flux (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) :
    Converges (AdSSeries.a Ψ χ * AdSSeries.g Ψ) τ r :=
  cal.conv_mul _ _ (conv_a cal h) (conv_g cal h)

/-- The sum of `g = (1 - y) ∂_y Ψ - 2 Ψ`. -/
theorem ev_g (p : At τ r t y) (h : ConvergesAll Ψ χ τ r) : Ev τ r t y (AdSSeries.g Ψ)
    ((1 - y) * eval (dy Ψ) (t, y) - 2 * eval Ψ (t, y)) := by
  unfold AdSSeries.g
  exact p.sub (p.mul (p.sub p.one p.var) (p.of (p.cal.conv_dy _ h.psi)))
    (p.mul p.two (p.of h.psi))

/-- The sum of the energy density `e = (1 - y)³ (4 y g² + (1 - y) χ²)`. -/
theorem ev_e (p : At τ r t y) (h : ConvergesAll Ψ χ τ r) : Ev τ r t y (AdSSeries.e Ψ χ)
    ((1 - y) ^ 3 * (4 * y * eval (AdSSeries.g Ψ) (t, y) ^ 2 + (1 - y) * eval χ (t, y) ^ 2)) := by
  unfold AdSSeries.e AdSSeries.quad
  exact p.mul (p.pow (p.sub p.one p.var) 3)
    (p.add (p.mul (p.mul p.four p.var) (p.pow (p.of (conv_g p.cal h)) 2))
      (p.mul (p.sub p.one p.var) (p.pow (p.of h.chi) 2)))

/-- The sum of the speed `a = A P`. -/
theorem ev_a (p : At τ r t y) (h : ConvergesAll Ψ χ τ r) : Ev τ r t y (AdSSeries.a Ψ χ)
    (eval (AdSSeries.A Ψ χ) (t, y) * eval (AdSSeries.P Ψ χ) (t, y)) := by
  rw [AdSSeries.a_eq_A_mul_P]
  exact p.mul (p.of h.metric) (p.of h.expo)

/-! ## The formal exponential is the exponential -/

/-- Uniqueness for a linear equation in `y`. If `p' = (e/2) p` and `d' = -e/2` on `[0, y]`, with
`p(0) = 1` and `d(0) = 0`, then `p(y) = exp(-d(y))`. -/
theorem mul_exp_eq_one {p d e dp dd : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hp : ∀ v ∈ Icc (0 : ℝ) y, HasDerivAt p (dp v) v)
    (hd : ∀ v ∈ Icc (0 : ℝ) y, HasDerivAt d (dd v) v)
    (h1 : ∀ v ∈ Icc (0 : ℝ) y, dd v = -1 / 2 * e v)
    (h2 : ∀ v ∈ Icc (0 : ℝ) y, 2 * dp v = e v * p v)
    (p0 : p 0 = 1) (d0 : d 0 = 0) : p y = Real.exp (-d y) := by
  have hderiv : ∀ v ∈ Icc (0 : ℝ) y, HasDerivAt (fun w => p w * Real.exp (d w)) 0 v := by
    intro v hv
    have hmul : HasDerivAt (fun w => p w * Real.exp (d w))
        (dp v * Real.exp (d v) + p v * (Real.exp (d v) * dd v)) v :=
      (hp v hv).fun_mul (hd v hv).exp
    have hz : dp v * Real.exp (d v) + p v * (Real.exp (d v) * dd v) = 0 := by
      linear_combination (p v * Real.exp (d v)) * h1 v hv + (Real.exp (d v) / 2) * h2 v hv
    rwa [hz] at hmul
  have hconst : p y * Real.exp (d y) = p 0 * Real.exp (d 0) :=
    constant_of_has_deriv_right_zero (f := fun w => p w * Real.exp (d w)) (a := 0) (b := y)
      (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hderiv v ⟨hv.1, hv.2.le⟩).hasDerivWithinAt) y (right_mem_Icc.2 hy)
  have hone : p y * Real.exp (d y) = 1 := by
    rw [hconst, p0, d0, Real.exp_zero, mul_one]
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left hone

/-- The sum of the formal exponential `P` is `exp(-δ)`, for `0 ≤ y < r`. -/
theorem eval_P (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) (hr : 0 < r)
    (ht : t ∈ Ioo (-τ) τ) (hy : y ∈ Ico (0 : ℝ) r) :
    eval (AdSSeries.P Ψ χ) (t, y) = Real.exp (-eval (AdSSeries.δ Ψ χ) (t, y)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hin : ∀ v ∈ Icc (0 : ℝ) y, v ∈ Ioo (-r) r := fun v hv =>
    ⟨by linarith [hv.1], lt_of_le_of_lt hv.2 hy.2⟩
  have h1 : ∀ v ∈ Icc (0 : ℝ) y, eval (dy (AdSSeries.δ Ψ χ)) (t, v) =
      -1 / 2 * eval (AdSSeries.e Ψ χ) (t, v) := fun v hv =>
    have p : At τ r t v := ⟨cal, ht, hin v hv⟩
    (p.of (cal.conv_dy _ h.delta)).congr (p.mul (p.cst (-1 / 2)) (p.of (conv_e cal h)))
      (AdSSeries.dy_δ Ψ χ)
  have h2 : ∀ v ∈ Icc (0 : ℝ) y, 2 * eval (dy (AdSSeries.P Ψ χ)) (t, v) =
      eval (AdSSeries.e Ψ χ) (t, v) * eval (AdSSeries.P Ψ χ) (t, v) := fun v hv =>
    have p : At τ r t v := ⟨cal, ht, hin v hv⟩
    (p.mul p.two (p.of (cal.conv_dy _ h.expo))).congr
      (p.mul (p.of (conv_e cal h)) (p.of h.expo)) (AdSSeries.two_mul_dy_P Ψ χ)
  exact mul_exp_eq_one (p := fun w => eval (AdSSeries.P Ψ χ) (t, w))
    (d := fun w => eval (AdSSeries.δ Ψ χ) (t, w))
    (e := fun w => eval (AdSSeries.e Ψ χ) (t, w))
    (dp := fun w => eval (dy (AdSSeries.P Ψ χ)) (t, w))
    (dd := fun w => eval (dy (AdSSeries.δ Ψ χ)) (t, w)) hy.1
    (fun v hv => cal.hasDerivAt_dy _ h.expo t v ht (hin v hv))
    (fun v hv => cal.hasDerivAt_dy _ h.delta t v ht (hin v hv)) h1 h2
    (cal.eval_axis_of h.expo (AdSSeries.coeff₂_P_zero Ψ χ) ht h0)
    (cal.eval_axis_of h.delta (c := 0)
      (fun m => by rw [AdSSeries.coeff₂_δ_zero, ite_self]) ht h0)

/-! ## The derived fields are sums of series -/

/-- The field `g` is the sum of the series `g`. -/
theorem g_eq (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : (fields Ψ χ).g (t, y) = eval (AdSSeries.g Ψ) (t, y) := by
  have p : At τ r t y := ⟨cal, ht, hy⟩
  have hd : AdSRegular.dy (eval Ψ) t y = eval (dy Ψ) (t, y) :=
    (cal.hasDerivAt_dy Ψ h.psi t y ht hy).deriv
  show (1 - y) * AdSRegular.dy (eval Ψ) t y - 2 * eval Ψ (t, y) = _
  rw [hd, (ev_g p h).val]

/-- The energy density is the sum of the series `e`. -/
theorem energy_eq (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : (fields Ψ χ).energy (t, y) = eval (AdSSeries.e Ψ χ) (t, y) := by
  have p : At τ r t y := ⟨cal, ht, hy⟩
  have hg := g_eq cal h ht hy
  show (1 - y) ^ 3 * (4 * y * (fields Ψ χ).g (t, y) ^ 2 + (1 - y) * eval χ (t, y) ^ 2) = _
  rw [hg, (ev_e p h).val]

/-- The speed `A e^{-δ}` is the sum of the series `a`, for `0 ≤ y < r`. -/
theorem speed_eq (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) (hr : 0 < r)
    (ht : t ∈ Ioo (-τ) τ) (hy : y ∈ Ico (0 : ℝ) r) :
    (fields Ψ χ).speed (t, y) = eval (AdSSeries.a Ψ χ) (t, y) := by
  have p : At τ r t y := ⟨cal, ht, ⟨by linarith [hy.1], hy.2⟩⟩
  show eval (AdSSeries.A Ψ χ) (t, y) * Real.exp (-eval (AdSSeries.δ Ψ χ) (t, y)) = _
  rw [(ev_a p h).val, eval_P cal h hr ht hy]

/-- The flux is the sum of the series `a g`, for `0 ≤ y < r`. -/
theorem flux_eq (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) (hr : 0 < r)
    (ht : t ∈ Ioo (-τ) τ) (hy : y ∈ Ico (0 : ℝ) r) :
    (fields Ψ χ).flux (t, y) = eval (AdSSeries.a Ψ χ * AdSSeries.g Ψ) (t, y) := by
  have p : At τ r t y := ⟨cal, ht, ⟨by linarith [hy.1], hy.2⟩⟩
  show (fields Ψ χ).speed (t, y) * (fields Ψ χ).g (t, y) = _
  rw [speed_eq cal h hr ht hy, g_eq cal h ht p.hy,
    (p.mul (p.of (conv_a cal h)) (p.of (conv_g cal h))).val]

/-- The derivative in `y` of the flux is the sum of the series `∂_y (a g)`, for `0 < y < r`. -/
theorem dy_flux_eq (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (0 : ℝ) r) : AdSRegular.dy (fields Ψ χ).flux t y =
      eval (dy (AdSSeries.a Ψ χ * AdSSeries.g Ψ)) (t, y) := by
  have hr : 0 < r := hy.1.trans hy.2
  have hy' : y ∈ Ioo (-r) r := ⟨by linarith [hy.1], hy.2⟩
  have hev : (fun v => (fields Ψ χ).flux (t, v)) =ᶠ[𝓝 y]
      fun v => eval (AdSSeries.a Ψ χ * AdSSeries.g Ψ) (t, v) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    exact flux_eq cal h hr ht ⟨hv.1.le, hv.2⟩
  exact hev.deriv_eq.trans (cal.hasDerivAt_dy _ (conv_flux cal h) t y ht hy').deriv

/-! ## The lower bound for `A` -/

/-- The geometric bound on the coefficients of `1 - A` gives `A ≥ 99/100` for `|t| < τ` and
`0 ≤ y ≤ 1`. -/
theorem metric_ge {b : ℝ} (hr : 1 < r) (cal : EvalCalculus τ r)
    (hA : Converges (AdSSeries.A Ψ χ) τ r) (hb : 0 ≤ b) (hbτ : b * τ ≤ 1 / 2)
    (hsmall : ∀ m n : ℕ, |coeff₂ (1 - AdSSeries.A Ψ χ) m n| ≤ 1 / 400 * b ^ m * (1 / 2) ^ n)
    (ht : t ∈ Ioo (-τ) τ) (hy : y ∈ Icc (0 : ℝ) 1) :
    99 / 100 ≤ eval (AdSSeries.A Ψ χ) (t, y) := by
  have hy' : y ∈ Ioo (-r) r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have p : At τ r t y := ⟨cal, ht, hy'⟩
  have hE := p.sub p.one (p.of hA)
  have habs_t : |t| < τ := abs_lt.2 ⟨ht.1, ht.2⟩
  have hbt : b * |t| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left habs_t.le hb).trans hbτ
  have habs_y : |y| = y := abs_of_nonneg hy.1
  have hby : 1 / 2 * |y| ≤ 1 / 2 := by
    rw [habs_y]
    linarith [hy.2]
  have hbound := cal.abs_eval_le _ hE.conv (1 / 400) b (1 / 2) t y hb (by norm_num) hsmall ht hy'
    (by linarith) (by linarith)
  rw [hE.val] at hbound
  have hD : 1 / 4 ≤ (1 - b * |t|) * (1 - 1 / 2 * |y|) := by
    nlinarith [mul_nonneg (sub_nonneg.2 (show (1 : ℝ) / 2 ≤ 1 - b * |t| by linarith))
      (sub_nonneg.2 (show (1 : ℝ) / 2 ≤ 1 - 1 / 2 * |y| by linarith))]
  have hle : 1 / 400 / ((1 - b * |t|) * (1 - 1 / 2 * |y|)) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 := (abs_le.1 (hbound.trans hle)).2
  linarith

/-! ## The regular system -/

/-- **From formal identities to the regular system.** Let `Ψ χ` be formal series that satisfy the
two formal evolution equations, and let the six series of `ConvergesAll` converge on a box
`|t| < τ`, `|y| < r` with `r > 1` on which the calculus `EvalCalculus` holds. If the sum of `A`
is at least `99/100` for `0 ≤ y ≤ 1`, the sums `fields Ψ χ` solve the regular system on the
box. -/
theorem solves_of_formal (hr : 1 < r) (cal : EvalCalculus τ r) (h : ConvergesAll Ψ χ τ r)
    (h1 : dt Ψ = AdSSeries.a Ψ χ * χ)
    (h2 : dt χ = 8 * (AdSSeries.a Ψ χ * AdSSeries.g Ψ) +
      4 * Y * dy (AdSSeries.a Ψ χ * AdSSeries.g Ψ))
    (hA : ∀ t ∈ Ioo (-τ) τ, ∀ y ∈ Icc (0 : ℝ) 1, 99 / 100 ≤ eval (AdSSeries.A Ψ χ) (t, y)) :
    (fields Ψ χ).Solves τ r := by
  have hr0 : 0 < r := by linarith
  have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr0⟩
  have h1r : (1 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact cal.contDiffOn Ψ h.psi
    · exact cal.contDiffOn χ h.chi
    · exact cal.contDiffOn (AdSSeries.A Ψ χ) h.metric
    · exact cal.contDiffOn (AdSSeries.δ Ψ χ) h.delta
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · show eval (AdSSeries.δ Ψ χ) (t, 0) = 0
      exact cal.eval_axis_of h.delta (c := 0)
        (fun m => by rw [AdSSeries.coeff₂_δ_zero, ite_self]) ht h0r
    · show eval (AdSSeries.A Ψ χ) (t, 0) = 1
      exact cal.eval_axis_of h.metric (AdSSeries.coeff₂_A_zero Ψ χ) ht h0r
    · have p : At τ r t 1 := ⟨cal, ht, h1r⟩
      have key := (p.sub p.one (p.of h.metric)).congr
        (p.mul (p.pow (p.sub p.one p.var) 2) (p.of h.mass)) (AdSSeries.one_sub_A Ψ χ)
      show eval (AdSSeries.A Ψ χ) (t, 1) = 1
      linear_combination (-1 : ℝ) * key
  · intro t ht y hy
    have hge := hA t ht y hy
    show 0 < eval (AdSSeries.A Ψ χ) (t, y)
    linarith
  · intro t ht y hy
    have hy' : y ∈ Ioo (-r) r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyc : y ∈ Ico (0 : ℝ) r := ⟨hy.1.le, hy'.2⟩
    have p : At τ r t y := ⟨cal, ht, hy'⟩
    have hsp := speed_eq cal h hr0 ht hyc
    have hfl := flux_eq cal h hr0 ht hyc
    have hen := energy_eq cal h ht hy'
    have hag := conv_flux cal h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd : AdSRegular.dt (eval Ψ) t y = eval (dt Ψ) (t, y) :=
        (cal.hasDerivAt_dt Ψ h.psi t y ht hy').deriv
      have hm := (p.of (cal.conv_dt _ h.psi)).congr
        (p.mul (p.of (conv_a cal h)) (p.of h.chi)) h1
      show AdSRegular.dt (eval Ψ) t y = (fields Ψ χ).speed (t, y) * eval χ (t, y)
      rw [hd, hm, hsp]
    · have hd : AdSRegular.dt (eval χ) t y = eval (dt χ) (t, y) :=
        (cal.hasDerivAt_dt χ h.chi t y ht hy').deriv
      have hm := (p.of (cal.conv_dt _ h.chi)).congr
        (p.add (p.mul p.eight (p.of hag))
          (p.mul (p.mul p.four p.var) (p.of (cal.conv_dy _ hag)))) h2
      have hdf := dy_flux_eq cal h ht ⟨hy.1, hy'.2⟩
      show AdSRegular.dt (eval χ) t y = 8 * (fields Ψ χ).flux (t, y) +
        4 * y * AdSRegular.dy (fields Ψ χ).flux t y
      rw [hd, hm, hfl, hdf]
    · have hd : AdSRegular.dy (eval (AdSSeries.A Ψ χ)) t y =
          eval (dy (AdSSeries.A Ψ χ)) (t, y) :=
        (cal.hasDerivAt_dy _ h.metric t y ht hy').deriv
      have hY := p.mul p.var (p.sub p.one p.var)
      have key := (p.mul hY (p.of (cal.conv_dy _ h.metric))).congr
        (p.sub (p.mul (p.add p.one p.var) (p.sub p.one (p.of h.metric)))
          (p.mul (p.cst (1 / 2)) (p.mul (p.mul hY (p.of h.metric)) (p.of (conv_e cal h)))))
        (AdSSeries.A_equation_half Ψ χ)
      show y * (1 - y) * AdSRegular.dy (eval (AdSSeries.A Ψ χ)) t y =
        (1 + y) * (1 - eval (AdSSeries.A Ψ χ) (t, y)) -
          y * (1 - y) * eval (AdSSeries.A Ψ χ) (t, y) * (fields Ψ χ).energy (t, y) / 2
      rw [hd, hen]
      linear_combination key
    · have hd : AdSRegular.dy (eval (AdSSeries.δ Ψ χ)) t y =
          eval (dy (AdSSeries.δ Ψ χ)) (t, y) :=
        (cal.hasDerivAt_dy _ h.delta t y ht hy').deriv
      have key := (p.of (cal.conv_dy _ h.delta)).congr
        (p.mul (p.cst (-1 / 2)) (p.of (conv_e cal h))) (AdSSeries.dy_δ Ψ χ)
      show AdSRegular.dy (eval (AdSSeries.δ Ψ χ)) t y = -(fields Ψ χ).energy (t, y) / 2
      rw [hd, hen]
      linear_combination key

/-- **The sums of the formal solution solve the regular system.** Let `τ > 0` and `r > 1`, let
the calculus `EvalCalculus τ r` hold, and let the series `psi c`, `chi c` and the series `A`, `δ`,
`P`, `Mm` built from them converge on the box `|t| < τ`, `|y| < r`. Suppose the coefficients of
`1 - A` are bounded by `(1/400) bᵐ (1/2)ⁿ` with `b τ ≤ 1/2`. Then the fields `F c` solve the
regular system on the box, they have the data `Ψ(0, y) = c`, `X(0, y) = 0` for `0 ≤ y ≤ 1`, and
`A(t, y) ≥ 99/100` for `|t| < τ`, `0 ≤ y ≤ 1`. -/
theorem solves_of_converges {τ r b : ℝ} (c : ℝ) (hτ : 0 < τ) (hr : 1 < r)
    (cal : EvalCalculus τ r)
    (hψ : Converges (AdSSeries.psi c) τ r) (hχ : Converges (AdSSeries.chi c) τ r)
    (hA : Converges (AdSSeries.A (AdSSeries.psi c) (AdSSeries.chi c)) τ r)
    (hδ : Converges (AdSSeries.δ (AdSSeries.psi c) (AdSSeries.chi c)) τ r)
    (hP : Converges (AdSSeries.P (AdSSeries.psi c) (AdSSeries.chi c)) τ r)
    (hM : Converges (AdSSeries.Mm (AdSSeries.psi c) (AdSSeries.chi c)) τ r)
    (hb : 0 ≤ b) (hbτ : b * τ ≤ 1 / 2)
    (hsmall : ∀ m n : ℕ, |coeff₂ (1 - AdSSeries.A (AdSSeries.psi c) (AdSSeries.chi c)) m n| ≤
      1 / 400 * b ^ m * (1 / 2) ^ n) :
    (F c).Solves τ r ∧ (∀ y ∈ Icc (0 : ℝ) 1, (F c).Ψ (0, y) = c) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, (F c).X (0, y) = 0) ∧
      ∀ t ∈ Ioo (-τ) τ, ∀ y ∈ Icc (0 : ℝ) 1, 99 / 100 ≤ (F c).A (t, y) := by
  have h : ConvergesAll (AdSSeries.psi c) (AdSSeries.chi c) τ r := ⟨hψ, hχ, hA, hδ, hP, hM⟩
  have hbd : ∀ t ∈ Ioo (-τ) τ, ∀ y ∈ Icc (0 : ℝ) 1,
      99 / 100 ≤ eval (AdSSeries.A (AdSSeries.psi c) (AdSSeries.chi c)) (t, y) :=
    fun t ht y hy => metric_ge hr cal hA hb hbτ hsmall ht hy
  have h0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨by linarith, hτ⟩
  have hin : ∀ y ∈ Icc (0 : ℝ) 1, y ∈ Ioo (-r) r := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨solves_of_formal hr cal h (AdSSeries.psi_equation c) (AdSSeries.chi_equation c) hbd,
    fun y hy => ?_, fun y hy => ?_, hbd⟩
  · show eval (AdSSeries.psi c) (0, y) = c
    exact cal.eval_initial_of hψ (AdSSeries.coeff₂_psi_zero c) h0 (hin y hy)
  · show eval (AdSSeries.chi c) (0, y) = 0
    exact cal.eval_initial_of hχ (c := 0)
      (fun n => by rw [AdSSeries.coeff₂_chi_zero, ite_self]) h0 (hin y hy)

/-- **A nontrivial evolution from a convergent formal solution.** Under the hypotheses of
`solves_of_converges` on the box `|t| < τ`, `|y| < 2`, with `c ≠ 0` and `|c| ≤ ε`: for every `k`
there are a time `T > 0` and an evolution in the sense of `UnsolvedTargets.AdSDynamics` that
solves the system of U32 up to `T`, has data of size `ε` in the derivatives of order at most `k`,
and has `A(T, x) < 1` at some `x` in `(0, π/2)`. -/
theorem exists_evolution_of_converges {τ b c ε : ℝ} (hτ : 0 < τ) (cal : EvalCalculus τ 2)
    (hψ : Converges (AdSSeries.psi c) τ 2) (hχ : Converges (AdSSeries.chi c) τ 2)
    (hA : Converges (AdSSeries.A (AdSSeries.psi c) (AdSSeries.chi c)) τ 2)
    (hδ : Converges (AdSSeries.δ (AdSSeries.psi c) (AdSSeries.chi c)) τ 2)
    (hP : Converges (AdSSeries.P (AdSSeries.psi c) (AdSSeries.chi c)) τ 2)
    (hM : Converges (AdSSeries.Mm (AdSSeries.psi c) (AdSSeries.chi c)) τ 2)
    (hb : 0 ≤ b) (hbτ : b * τ ≤ 1 / 2)
    (hsmall : ∀ m n : ℕ, |coeff₂ (1 - AdSSeries.A (AdSSeries.psi c) (AdSSeries.chi c)) m n| ≤
      1 / 400 * b ^ m * (1 / 2) ^ n)
    (hc0 : c ≠ 0) (hcε : |c| ≤ ε) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 := by
  have hr : (1 : ℝ) < 2 := by norm_num
  obtain ⟨hs, hΨ, hX, hge⟩ := solves_of_converges c hτ hr cal hψ hχ hA hδ hP hM hb hbτ hsmall
  exact AdSRegular.evolution_of_data (F c) hτ hr hs hΨ hX hcε
    (fun y hy => hge 0 ⟨by linarith, hτ⟩ y hy) hc0 k

end
end Theory.AdSAnalytic
