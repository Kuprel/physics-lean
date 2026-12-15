import FromAxioms.Causality
import FromAxioms.Relativity

/-!
# Translation charges of the free massive particle

On a straight timelike segment the action is minus m c² times elapsed
proper time. We vary both space and time at the endpoint. The coefficient
of a spatial translation is the momentum and that of a time translation
is minus the energy. Varying a vertex of two successive segments then
shows exactly when these charges are conserved.

This is the free proper-time action on polygonal paths. The choice of
action is physical input. A null segment has zero proper time and is
excluded from the derivative and charge theorems.
-/

namespace FromAxioms.FreeAction
open Causality
open scoped InnerProductSpace

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c m : ℝ} {u v : E × ℝ}

/-- Proper time multiplied by c. -/
def length (c : ℝ) (u : E × ℝ) : ℝ := Real.sqrt ((c * u.2)^2 - ‖u.1‖^2)

def action (m c : ℝ) (u : E × ℝ) : ℝ := -(m*c) * length c u

/-- In time units the temporal component of this vector is energy divided by c². -/
def four (m c : ℝ) (u : E × ℝ) := (m*c / length c u) • u

def energy (m c : ℝ) (u : E × ℝ) := c^2 * (four m c u).2

def momentum (m c : ℝ) (u : E × ℝ) := (four m c u).1

/-- The operational characterization uses only the derivative of the action. -/
def Charges (m c : ℝ) (u : E × ℝ) (p : E) (H : ℝ) : Prop :=
  ∀ a : E × ℝ, HasDerivAt (fun s : ℝ => action m c (u + s • a))
    (⟪p, a.1⟫_ℝ - H * a.2) 0

omit [InnerProductSpace ℝ E] in
theorem translation (m c : ℝ) (p q a : E × ℝ) :
    action m c ((q+a)-(p+a)) = action m c (q-p) := by rw [add_sub_add_right_eq_sub]

omit [InnerProductSpace ℝ E] in
theorem positive (hu : BeforeC c 0 u) : 0 < (c * u.2)^2 - ‖u.1‖^2 := by
  rw [BeforeC, sub_zero] at hu
  exact sub_pos.mpr (pow_lt_pow_left₀ hu (norm_nonneg _) (by decide))

omit [InnerProductSpace ℝ E] in
theorem length_pos (hu : BeforeC c 0 u) : 0 < length c u :=
  Real.sqrt_pos.mpr (positive hu)

omit [InnerProductSpace ℝ E] in
theorem square (hu : BeforeC c 0 u) :
    length c u ^ 2 = (c * u.2)^2 - ‖u.1‖^2 :=
  Real.sq_sqrt (positive hu).le

/-- Endpoint variation gives all the translation charges at once. -/
theorem charges (m : ℝ) (hu : BeforeC c 0 u) :
    Charges m c u (momentum m c u) (energy m c u) := by
  intro a
  have hx : HasDerivAt (fun s : ℝ => u.1 + s • a.1) a.1 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const a.1).const_add u.1)
  have ht : HasDerivAt (fun s : ℝ => c * (u.2 + s * a.2)) (c*a.2) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const a.2).const_add u.2).const_mul c)
  have ds := ((ht.pow 2).sub hx.norm_sq).sqrt (by simpa using (positive hu).ne')
  have da := ds.const_mul (-(m*c))
  change HasDerivAt (fun s : ℝ => -(m*c) * Real.sqrt
    ((c * (u.2 + s * a.2))^2 - ‖u.1 + s • a.1‖^2)) _ 0
  apply da.congr_deriv
  simp only [momentum, energy, four, length, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    real_inner_smul_left, Pi.sub_apply, Pi.pow_apply, zero_smul, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The derivative determines the charges uniquely. -/
theorem Charges.unique {p p' : E} {H H' : ℝ} (a : Charges m c u p H)
    (b : Charges m c u p' H') : p = p' ∧ H = H' := by
  have h (d : E × ℝ) := (a d).unique (b d)
  constructor
  · have e : ⟪p-p',p-p'⟫_ℝ = 0 := by
      rw [inner_sub_left, sub_eq_zero]
      simpa using h (p-p',0)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp e)
  · simpa using h (0,1)

theorem four_velocity (m c : ℝ) (u : E × ℝ) :
    four m c u = m • ((length c u / c)⁻¹ • u) := by
  unfold four
  rw [smul_smul, inv_div, ← mul_div_assoc]

/-- Stationarity at a joint of two straight segments, with fixed outer endpoints. -/
def Stationary (m c : ℝ) (u v : E × ℝ) : Prop :=
  ∀ a : E × ℝ, HasDerivAt (fun s : ℝ =>
    action m c (u + s • a) + action m c (v - s • a)) 0 0

theorem stationary_iff (m : ℝ) (hu : BeforeC c 0 u) (hv : BeforeC c 0 v) :
    Stationary m c u v ↔ momentum m c u = momentum m c v ∧ energy m c u = energy m c v := by
  have changeAt (a : E × ℝ) := (charges m hu a).add (charges m hv (-a))
  simp only [Prod.fst_neg, Prod.snd_neg, smul_neg, ← sub_eq_add_neg, inner_neg_right,
    mul_neg, sub_neg_eq_add] at changeAt
  constructor
  · intro h
    apply (charges m hu).unique
    intro a
    have z := (changeAt a).unique (h a)
    apply (charges m hu a).congr_deriv
    linarith
  · rintro ⟨hp,hH⟩ a
    apply (changeAt a).congr_deriv
    rw [hp,hH]
    ring

/-- The quadratic relation follows for the charges defined by variation. -/
theorem mass_shell {p : E} {H : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hu : BeforeC c 0 u) (h : Charges m c u p H) :
    0 < H ∧ H^2 = ‖p‖^2 * c^2 + m^2 * c^4 := by
  obtain ⟨rfl,rfl⟩ := (charges m hu).unique h
  have ht : 0 < u.2 := by
    rw [BeforeC, sub_zero] at hu
    exact pos_of_mul_pos_right ((norm_nonneg _).trans_lt hu) hc.le
  have hl := length_pos hu
  simp only [energy, momentum, four, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg (div_pos (mul_pos hm hc) hl).le]
  exact ⟨by positivity, by
    field_simp
    rw [square hu]
    ring⟩

/-- With positive mass the only stationary joint lies on a straight
worldline. Changing the duration of an inertial leg leaves its charges alone. -/
theorem stationary_straight (hm : 0 < m) (hc : 0 < c)
    (hu : BeforeC c 0 u) (hv : BeforeC c 0 v) :
    Stationary m c u v ↔ ∃ t : ℝ, 0 < t ∧ v = t • u := by
  rw [stationary_iff m hu hv]
  have hu' := length_pos hu
  have hv' := length_pos hv
  constructor
  · rintro ⟨hp,he⟩
    have hf : four m c u = four m c v :=
      Prod.ext hp (mul_left_cancel₀ (pow_ne_zero 2 hc.ne') he)
    refine ⟨_, div_pos hv' hu', ?_⟩
    calc
      v = (length c v / (m*c)) • four m c v := by
        rw [four, smul_smul, div_mul_div_cancel₀ (mul_pos hm hc).ne', div_self hv'.ne', one_smul]
      _ = _ := by rw [← hf, four, smul_smul, div_mul_div_cancel₀ (mul_pos hm hc).ne']
  · rintro ⟨t,ht,rfl⟩
    have hlen : length c (t • u) = t * length c u := by
      apply (sq_eq_sq₀ hv'.le (mul_pos ht hu').le).mp
      rw [square hv, mul_pow t, square hu, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le]
      ring
    have hf : four m c (t • u) = four m c u := by
      rw [four, four, hlen, smul_smul]
      congr 1
      field_simp
    simp only [energy, momentum, hf, and_self]

theorem rest (m : ℝ) (hc : 0 < c) : Charges m c ((0 : E),1) 0 (m*c^2) := by
  have hu : BeforeC c 0 ((0 : E),1) := by simpa [BeforeC] using hc
  have h := charges m hu
  simpa [energy, momentum, four, length, Real.sqrt_sq hc.le, mul_div_cancel_right₀ _ hc.ne',
    mul_comm m (c^2)] using h

/-- The older one-axis formula agrees with the translation charges.
If the new observer moves at v, the old origin moves at -v. -/
theorem signed_boost (m : ℝ) (hc : 0 < c) {v : ℝ} (hv : v ∈ Set.Ioo (-c) c) :
    Charges m c (-v,1) ((Relativity.lorentz c).fourMomentum m v 0)
      (c^2 * (Relativity.lorentz c).fourMomentum m v 1) := by
  have hu : BeforeC c 0 (-v,1) := by simpa [BeforeC, Real.norm_eq_abs] using abs_lt.mpr hv
  obtain ⟨hp,he,_⟩ := Relativity.lorentz_energy_momentum c hc m hv
  have hlen : length c (-v,1) = c * Real.sqrt (1 - v^2 / c^2) := by
    simp only [length, mul_one, norm_neg, Real.norm_eq_abs, sq_abs]
    rw [show c ^ 2 - v ^ 2 = c ^ 2 * (1 - v ^ 2 / c ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hf : m*c / length c (-v,1) = Relativity.gam c (-v) * m := by
    rw [hlen, Relativity.gam_neg, Relativity.gam]
    field_simp
  rw [hp, he]
  simpa [momentum, energy, four, hf, mul_comm (c^2)] using charges m hu

open Filter Topology in
/-- The leading kinetic energy at small velocity in any spatial dimension.
Subtract rest energy before dividing by the speed squared. -/
theorem low_speed (m : ℝ) (hc : 0 < c) :
    Tendsto (fun x : E => (energy m c (x,1) - m*c^2) / ‖x‖^2)
      (𝓝[≠] 0) (𝓝 (m/2)) := by
  let L := fun x : E => length c (x,1)
  have hL : L 0 = c := by simp [L,length,Real.sqrt_sq hc.le]
  have con : Continuous L := by unfold L length; fun_prop
  have t : ContinuousAt (fun x : E => m*c^2 / (L x * (c + L x))) 0 :=
    continuousAt_const.div (con.continuousAt.mul (continuousAt_const.add con.continuousAt))
      (by rw [hL]; positivity)
  have eq : m*c^2 / (L 0 * (c + L 0)) = m/2 := by rw [hL]; field_simp; ring
  rw [← eq]
  apply (t.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have small : ∀ᶠ x : E in 𝓝[≠] 0, ‖x‖ < c :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hc))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [small, self_mem_nhdsWithin] with x hx hn
  have hn' := norm_ne_zero_iff.mpr (show x ≠ 0 from hn)
  have hu : BeforeC c 0 (x,1) := by simpa [BeforeC] using hx
  have pos : 0 < L x := length_pos hu
  have sq : L x ^ 2 = c^2 - ‖x‖^2 := by simpa [L] using square hu
  change m*c^2 / (L x * (c + L x)) = (c^2 * (m*c / L x * 1) - m*c^2) / ‖x‖^2
  field_simp
  linear_combination m * sq

end
end FromAxioms.FreeAction
