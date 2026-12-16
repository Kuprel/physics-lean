import FromAxioms.QuantumField

/-!
# The leading slow-roll vacuum mode

For the canonical oscillator v″+(k²−2/τ²)v=0, remove the incoming
wave by writing v=exp(−ikτ)w/√(2k). Adiabatic initial data mean
w tends to 1 and w′ to zero in the infinite past. The Wronskian of
two such envelopes has constant modulus, giving uniqueness without
specifying a finite initial time.
-/
namespace FromAxioms.AdiabaticMode
open Filter Topology Complex QuantumField
noncomputable section

structure Incoming (k : ℝ) (w p : ℝ → ℂ) : Prop where
  first : ∀ t : ℝ, t < 0 → HasDerivAt w (p t) t
  second : ∀ t : ℝ, t < 0 →
    HasDerivAt p (2*I*k*p t + 2*w t/(t:ℂ)^2) t
  past : Tendsto w atBot (𝓝 1)
  rest : Tendsto p atBot (𝓝 0)

def envelope (k t : ℝ) := 1 - I/(k:ℂ) * (t:ℂ)⁻¹
def speed (k t : ℝ) := I/(k:ℂ) * ((t:ℂ)⁻¹)^2

variable {k : ℝ}

theorem solution (hk : 0 < k) : Incoming k (envelope k) (speed k) := by
  have hi : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atBot (𝓝 0) := by
    simpa [Function.comp_def] using! (continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atBot_zero (𝕜 := ℝ))
  have der (t : ℝ) (ht : t < 0) :
      HasDerivAt (fun t : ℝ => (t:ℂ)⁻¹) (-((t:ℂ)⁻¹)^2) t := by
    simpa [inv_pow,neg_div] using! (hasDerivAt_id' t).ofReal_comp.inv
      (by exact_mod_cast ht.ne)
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    simpa [speed,envelope] using! ((der t ht).const_mul (I/(k:ℂ))).const_sub 1
  · intro t ht
    have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have tn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne
    convert ((der t ht).pow 2).const_mul (I/(k:ℂ)) using 1 <;> try rfl
    simp [speed,envelope]
    field_simp
    linear_combination ((k:ℂ) * t) * I_sq
  · simpa [envelope] using! (hi.const_mul (I/(k:ℂ))).const_sub 1
  · unfold speed
    simpa using! (hi.pow 2).const_mul (I/(k:ℂ))

theorem envelope_size (k t : ℝ) :
    ‖envelope k t‖^2 = 1 + (k*t)⁻¹^2 := by
  rw [envelope,Complex.sq_norm,normSq_apply,div_eq_mul_inv,← Complex.ofReal_inv,
    ← Complex.ofReal_inv]
  simp [mul_pow]; ring

theorem nonzero (k t : ℝ) : envelope k t ≠ 0 := by
  have h := envelope_size k t
  intro e
  rw [e,norm_zero] at h
  nlinarith [sq_nonneg ((k*t)⁻¹)]

private theorem past_constant {f : ℝ → ℂ} {a : ℂ} (lim : Tendsto f atBot (𝓝 a))
    (hd : ∀ t : ℝ, t < 0 → HasDerivAt f 0 t) {t : ℝ} (ht : t < 0) : f t = a := by
  have eq : (fun _ : ℝ => f t) =ᶠ[atBot] f := by
    filter_upwards [eventually_lt_atBot (0:ℝ)] with s hs
    apply (convex_Iio (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (f := f) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      _ ht hs
    intro x hx
    rw [fderivWithin_of_isOpen isOpen_Iio hx,(hd x hx).hasFDerivAt.fderiv]
    ext; simp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' eq) lim

theorem unique (hk : 0 < k) {w p : ℝ → ℂ} (h : Incoming k w p)
    {t : ℝ} (ht : t < 0) : w t = envelope k t := by
  have b := solution hk
  let W := fun t => p t * envelope k t - w t * speed k t
  have diff (s : ℝ) (hs : s < 0) : HasDerivAt W (2*I*k*W s) s := by
    convert ((h.second s hs).mul (b.first s hs)).sub ((h.first s hs).mul (b.second s hs)) using 1 <;> try rfl
    unfold W
    ring
  have lim : Tendsto W atBot (𝓝 0) := by
    simpa [W] using! (h.rest.mul b.past).sub (h.past.mul b.rest)
  have van (s : ℝ) (hs : s < 0) : W s = 0 := by
    have l : Tendsto (fun r => W r * star (W r)) atBot (𝓝 0) := by
      simpa using! lim.mul lim.star
    have eq := past_constant l (fun r hr => by
      convert (diff r hr).mul (diff r hr).star using 1 <;> try rfl
      simp
      ring) hs
    simpa using eq
  have r : Tendsto (w / envelope k) atBot (𝓝 1) := by
    simpa using! h.past.div b.past one_ne_zero
  have eq := past_constant r (fun s hs => by
    have der := (h.first s hs).div (b.first s hs) (nonzero _ _)
    rw [show p s * envelope k s - w s * speed k s = 0 from van s hs,zero_div] at der
    exact der) ht
  exact (div_eq_one_iff_eq (nonzero k t)).mp eq

def mode (k : ℝ) (w : ℝ → ℂ) (t : ℝ) :=
  phase (-k*t) * w t / (Real.sqrt (2*k) : ℂ)

def velocity (k : ℝ) (w p : ℝ → ℂ) (t : ℝ) :=
  phase (-k*t) * (p t - I*k*w t) / (Real.sqrt (2*k) : ℂ)

theorem oscillator {w p : ℝ → ℂ} (h : Incoming k w p) {t : ℝ} (ht : t < 0) :
    HasDerivAt (mode k w) (velocity k w p t) t ∧
    HasDerivAt (velocity k w p) ((2/(t:ℂ)^2-(k:ℂ)^2) * mode k w t) t := by
  have e := phase_derivative ((hasDerivAt_id' t).const_mul (-k))
  constructor
  · convert (e.mul (h.first t ht)).div_const (Real.sqrt (2*k):ℂ) using 1 <;> try rfl
    simp [velocity]
    ring
  · convert (e.mul ((h.second t ht).sub ((h.first t ht).const_mul (I*k)))).div_const
      (Real.sqrt (2*k):ℂ) using 1 <;> try rfl
    simp only [mode,mul_one,ofReal_neg,Pi.sub_apply]
    linear_combination -(phase (-k*t) * (k:ℂ)^2 * w t / (Real.sqrt (2*k):ℂ)) * I_sq

theorem power (hk : 0 < k) {w p : ℝ → ℂ} (h : Incoming k w p)
    {t : ℝ} (ht : t < 0) :
    ‖mode k w t‖^2 = (1 + (k*t)⁻¹^2)/(2*k) := by
  rw [mode,norm_div,norm_mul,norm_phase,one_mul,div_pow,unique hk h ht,
    envelope_size,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

end
end FromAxioms.AdiabaticMode
