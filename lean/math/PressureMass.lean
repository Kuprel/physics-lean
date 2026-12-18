import math.ThermalLimit

/-!
# Mean energy and the Euclidean mass exponent

For a positive signal `exp (p t)` with supporting slopes `-e t` the
large-time mass and the limit of the tilted energies coincide. A bound
on every tilted energy is equivalent to an exponential upper bound, with
the same exponent, even when the original bound only holds on a cofinal set.
-/

namespace Theory.PressureSlope
noncomputable section
open Filter Set Topology Real

variable {p e : ℝ → ℝ} {m x y : ℝ}

theorem Energy.antitone (h : Energy p e) : AntitoneOn e (Ioi 0) := by
  intro x hx y hy le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  exact neg_le_neg_iff.mp ((h x hx).ordered (h y hy) hx hy lt)

theorem Energy.bracket (h : Energy p e) (hx : 0 < x) (xy : x ≤ y) :
    p x - e x * (y-x) ≤ p y ∧ p y ≤ p x - e y * (y-x) := by
  have hy := hx.trans_le xy
  constructor <;> linarith [h x hx y hy,h y hy x hx]

theorem Energy.upper (h : Energy p e) (hm : ∀ t, 0 < t → m ≤ e t)
    (hx : 0 < x) (xy : x ≤ y) : p y ≤ p x - m * (y-x) := by
  apply (h.bracket hx xy).2.trans
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hm _ (hx.trans_le xy)) (sub_nonneg.mpr xy)) _

theorem Energy.sparse (h : Energy p e) :
    (∃ C, ∃ᶠ t in atTop, p t ≤ C - m*t) ↔ ∀ t, 0 < t → m ≤ e t := by
  constructor
  · rintro ⟨C,hC⟩ x hx
    by_contra! lt
    obtain ⟨t,ht,hx',hb⟩ := (hC.and_eventually
      ((eventually_ge_atTop x).and (eventually_gt_atTop ((C-p x-e x*x)/(m-e x))))).exists
    have := (div_lt_iff₀ (sub_pos.mpr lt)).mp hb
    linarith [(h.bracket hx hx').1]
  · intro hm
    refine ⟨p 1 + m,Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht
    linarith [h.upper hm zero_lt_one ht]

theorem Energy.floor (h : Energy p e) (he : Tendsto e atTop (𝓝 m)) (hx : 0 < x) :
    m ≤ e x := by
  apply le_of_tendsto he
  filter_upwards [eventually_ge_atTop x] with t ht
  exact h.antitone hx (hx.trans_le ht) ht

/-- Equality of the large-time mass and the zero-temperature energy. -/
theorem Energy.mass (h : Energy p e) :
    Tendsto (fun t : ℝ => -p t / t) atTop (𝓝 m) ↔ Tendsto e atTop (𝓝 m) := by
  constructor
  · intro hm
    have u : Tendsto (fun t : ℝ => p t / t) atTop (𝓝 (-m)) := by
      simpa only [neg_div,neg_neg] using hm.neg
    have v := linear (a := fun t => -e t) ((eventually_gt_atTop 0).mono fun t ht => h t ht) u
    simpa using v.neg
  intro he
  apply tendsto_order.2
  constructor
  · intro a ha
    have d := (tendsto_id.const_div_atTop (p 1 + m)).eventually_lt_const (sub_pos.mpr ha)
    filter_upwards [d,eventually_ge_atTop 1] with t ht t1
    have pos := zero_lt_one.trans_le t1
    rw [lt_div_iff₀ pos]
    linarith [(div_lt_iff₀ pos).mp ht,h.upper (fun _ => h.floor he) zero_lt_one t1]
  · intro b hb
    obtain ⟨x,hx,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and (he.eventually_lt_const hb)).exists
    have d := (tendsto_id.const_div_atTop (-p x-e x*x)).eventually_lt_const (sub_pos.mpr hb')
    filter_upwards [d,eventually_ge_atTop x] with t ht xt
    have pos := hx.trans_le xt
    rw [div_lt_iff₀ pos]
    linarith [(div_lt_iff₀ pos).mp ht,(h.bracket hx xt).1]

/-- One lower signal estimate for every rate strictly above `m` rules
out a larger limiting mass. It need only hold on a cofinal set. -/
theorem Energy.threshold (h : Energy p e)
    (lo : ∀ x, 0 < x → m ≤ e x)
    (hi : ∀ r > m, ∃ C, ∃ᶠ t in atTop, C - r*t ≤ p t) :
    Tendsto e atTop (𝓝 m) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact ha.trans_le (lo _ ht)
  intro b hb
  obtain ⟨r,hr,rb⟩ := exists_between hb
  obtain ⟨C,hC⟩ := hi r hr
  obtain ⟨t,ht,h1,h2⟩ := (hC.and_eventually
    ((eventually_ge_atTop 1).and (eventually_gt_atTop ((p 1+b-C)/(b-r))))).exists
  have cut : e t < b := by
    by_contra! be
    have s := mul_le_mul_of_nonneg_right be (sub_nonneg.mpr h1)
    linarith [(div_lt_iff₀ (sub_pos.mpr rb)).mp h2,(h.bracket zero_lt_one h1).2]
  filter_upwards [eventually_ge_atTop t] with y hy
  have pos := zero_lt_one.trans_le h1
  exact lt_of_le_of_lt (h.antitone pos (pos.trans_le hy) hy) cut

end
end Theory.PressureSlope
