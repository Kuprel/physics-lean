import FromAxioms.VacuumPulse

/-!
# Expansion and localization in the same spacetime

The transformation v = log(1 + Hr)/H − t and r = exp(Ht)χ gives a flat
expanding patch inside the outgoing shell. Spatial slices continue through
the pulse. Outside it one can measure the angular sectional curvature
against the empty solution at the same areal radius.
-/
namespace FromAxioms.VacuumExpansion
noncomputable section
open VacuumPulse VacuumSource Filter Set
open scoped Topology

def nullCoord (H t r : ℝ) := Real.log (1 + H*r) / H - t
def shellRadius (H t v : ℝ) := (Real.exp (H*(t+v)) - 1) / H
def comoving (H t χ : ℝ) := Real.exp (H*t) * χ

variable {G M H t r χ : ℝ}

theorem radius_pos (hH : 0 < H) {v : ℝ} (ht : 0 < t + v) :
    0 < shellRadius H t v :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hH ht))) hH

theorem null_radius (hH : 0 < H) (t v : ℝ) :
    nullCoord H t (shellRadius H t v) = v := by
  unfold nullCoord shellRadius
  rw [mul_div_cancel₀ _ hH.ne', add_sub_cancel, Real.log_exp, mul_div_cancel_left₀ _ hH.ne']
  ring

theorem increasing (hH : 0 < H) (t : ℝ) :
    StrictMonoOn (nullCoord H t) (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x := hx
  unfold nullCoord
  gcongr

/-- The density is supported in a bounded annulus on each positive-time
slice. The two boundary radii are positive and finite. -/
theorem localized (M : ℝ) (hH : 0 < H) (ht : 0 < t) :
    0 < shellRadius H t 0 ∧ shellRadius H t 0 < shellRadius H t 1 ∧
    ∀ r > 0, r ∉ Icc (shellRadius H t 0) (shellRadius H t 1) →
      (density M).val (atRadius (nullCoord H t r) r) = 0 := by
  have ha := radius_pos hH (show 0 < t + 0 by linarith)
  have hb := radius_pos hH (show 0 < t + 1 by linarith)
  refine ⟨ha, ?_, ?_⟩
  · unfold shellRadius
    gcongr
    norm_num
  intro r hr hout
  apply supported
  change nullCoord H t r < 0 ∨ 1 < nullCoord H t r
  rcases not_and_or.mp hout with h | h
  · left
    exact (increasing hH t hr ha (lt_of_not_ge h)).trans_eq (null_radius hH t 0)
  · right
    exact (null_radius hH t 1).symm.trans_lt (increasing hH t hb hr (lt_of_not_ge h))

/-- Coordinate differentials along any differentiable curve. -/
theorem differentials {T X : ℝ → ℝ} {p a b : ℝ} (hT : HasDerivAt T a p)
    (hX : HasDerivAt X b p) (hH : 0 < H) (hX₀ : 0 < X p) :
    let r := comoving H (T p) (X p)
    let dr := H*r*a + Real.exp (H*T p)*b
    HasDerivAt (fun s => comoving H (T s) (X s)) dr p ∧
    HasDerivAt (fun s => nullCoord H (T s) (comoving H (T s) (X s)))
      (dr/(1+H*r)-a) p := by
  intro r dr
  have hr : 0 < r := mul_pos (Real.exp_pos _) hX₀
  have hd : HasDerivAt (fun s => comoving H (T s) (X s)) dr p := by
    convert ((hT.const_mul H).exp.mul hX) using 1 <;> try rfl
    unfold dr r comoving
    ring
  refine ⟨hd, ?_⟩
  have hn : 1 + H*r ≠ 0 := by positivity
  convert ((((hd.const_mul H).const_add 1).log hn).div_const H).sub hT using 1 <;> try rfl
  change dr/(1+H*r)-a = H*dr/(1+H*r)/H-a
  field_simp

/-- Radial block of the actual metric in the null chart. -/
def radial (g : Tensor F) (x : Point) (dv dr : ℝ) :=
  (g 0 0).val x * dv^2 + ((g 0 1).val x + (g 1 0).val x)*dv*dr + (g 1 1).val x * dr^2

/-- In (t,χ) coordinates the radial block is the expanding flat metric
plus a nonnegative term for G,M ≥ 0. -/
theorem pullback (G M : ℝ) (hH : 0 < H) (t : ℝ) (hχ : 0 < χ) (a b : ℝ) :
    let r := comoving H t χ
    let v := nullCoord H t r
    let dr := H*r*a + Real.exp (H*t)*b
    let dv := dr/(1+H*r)-a
    radial (metric G M H) (atRadius v r) dv dr =
      -a^2 + (Real.exp (H*t)*b)^2 + 2*G*M*Real.smoothTransition v/r * dv^2 := by
  intro r v dr dv
  have hr : 0 < r := mul_pos (Real.exp_pos _) hχ
  have hn : 1 + H*r ≠ 0 := by positivity
  have h00 : ((metric G M H) 0 0).val (atRadius v r) =
      -(1-2*G*M*Real.smoothTransition v/r-H^2*r^2) := by
    simp [metric, lapseFn, SphericalVacuum.metricF, Vaidya.factor, Schwarzschild.constFn,
      mass, profile, along, SphericalVacuum.R, SphericalVacuum.U, AntiDeSitter.expCoord,
      atRadius, Real.exp_neg, Real.exp_log hr,
      show (2 : F) = Schwarzschild.constFn 2 from (map_ofNat _ 2).symm]
    ring
  rw [radial, h00]
  change _ + ((1 : ℝ) + 1)*dv*dr + 0 * dr^2 = _
  unfold dv dr
  field_simp
  ring

theorem spacelike (hG : 0 < G) (hM : 0 < M) (hH : 0 < H) (t : ℝ)
    (hχ : 0 < χ) {b : ℝ} (hb : b ≠ 0) :
    let r := comoving H t χ
    let dr := Real.exp (H*t)*b
    0 < radial (metric G M H) (atRadius (nullCoord H t r) r) (dr/(1+H*r)) dr := by
  intro r dr
  have e := pullback G M hH t hχ 0 b
  dsimp only at e
  simp only [mul_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero] at e
  rw [e]
  apply add_pos_of_pos_of_nonneg
  · exact sq_pos_of_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hb)
  · have hr : 0 < comoving H t χ := mul_pos (Real.exp_pos _) hχ
    have ht := Real.smoothTransition.nonneg (nullCoord H t (comoving H t χ))
    positivity

/-- Each fixed χ in the open ball Hχ < 1 is eventually in the empty
interior. The time coordinate there measures comoving proper time. -/
theorem interior (hH : 0 < H) (hχ : 0 < χ) (hball : H*χ < 1) :
    ∀ᶠ t in atTop, nullCoord H t (comoving H t χ) < 0 := by
  have hd : 0 < 1 - H*χ := by linarith
  filter_upwards [eventually_gt_atTop (-Real.log (1-H*χ) / H)] with t ht
  have hx := (div_lt_iff₀ hH).mp ht
  have hex : Real.exp (-(t*H)) < 1-H*χ := by
    rw [← Real.lt_log_iff_exp_lt hd]
    linarith
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)] at hex
  unfold nullCoord comoving
  rw [sub_neg, div_lt_iff₀ hH, Real.log_lt_iff_lt_exp (by positivity), mul_comm H t]
  linarith

theorem late_metric (G M : ℝ) (hH : 0 < H) (hχ : 0 < χ) (hball : H*χ < 1) :
    ∀ᶠ t in atTop, ∀ a b : ℝ,
      let r := comoving H t χ
      let dr := H*r*a + Real.exp (H*t)*b
      radial (metric G M H) (atRadius (nullCoord H t r) r) (dr/(1+H*r)-a) dr =
        -a^2 + (Real.exp (H*t)*b)^2 := by
  filter_upwards [interior hH hχ hball] with t ht
  intro a b r dr
  rw [pullback G M hH t hχ a b, Real.smoothTransition.zero_of_nonpos ht.le]
  ring

/-- The angular scale comes from gθθ on the same comoving worldline. -/
def angularScale (g : Tensor F) (H χ t : ℝ) :=
  let r := comoving H t χ
  Real.sqrt ((g 2 2).val (atRadius (nullCoord H t r) r)) / χ

theorem scale_eq (G M H : ℝ) (hχ : 0 < χ) :
    angularScale (metric G M H) H χ = fun t => Real.exp (H*t) := by
  funext t
  have hr : 0 < comoving H t χ := mul_pos (Real.exp_pos _) hχ
  simp [angularScale, metric, SphericalVacuum.metricF, atRadius, SphericalVacuum.R,
    AntiDeSitter.expCoord, Real.exp_log hr, Real.sqrt_sq hr.le]
  exact mul_div_cancel_right₀ _ hχ.ne'

def clockRate (g : Tensor F) (H χ t : ℝ) :=
  let r := comoving H t χ
  let dr := H*r*1 + Real.exp (H*t)*0
  Real.sqrt (-radial g (atRadius (nullCoord H t r) r) (dr/(1+H*r)-1) dr)

def expansion (g : Tensor F) (H χ t : ℝ) :=
  deriv (angularScale g H χ) t / (angularScale g H χ t * clockRate g H χ t)

theorem expansion_limit (G M : ℝ) (hH : 0 < H) (hχ : 0 < χ) (hball : H*χ < 1) :
    Tendsto (expansion (metric G M H) H χ) atTop (𝓝 H) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [late_metric G M hH hχ hball] with t ht
  have hc : clockRate (metric G M H) H χ t = 1 := by
    dsimp only [clockRate]
    rw [ht 1 0]
    norm_num
  rw [expansion, hc, mul_one, scale_eq G M H hχ,
    (((hasDerivAt_id' t).const_mul H).exp).deriv]
  field_simp

end
end FromAxioms.VacuumExpansion
