import math.DampedSlope

/-!
# A mass bound from two energy readings

The corrected log slope uses the original correlation above its
plateau. The later reading may move by an arbitrary positive amount.
Both endpoints move the bound in the same direction.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

variable {s u v : ℝ}

def two (A : Data) (s t : ℝ) := (log (reduced A s) - log (reduced A t))/(t-s)

theorem log_diff (A : Data) (p : 0 < t) :
    HasDerivAt (fun r => log (reduced A r)) (-estimate A t) t := by
  refine ((reduced_diff A p).log (reduced_pos A p).ne').congr_deriv ?_
  have q := A.pos _ p
  have h : 0 < factor t := by unfold factor; positivity
  rw [current,reduced,estimate]
  field_simp

theorem intermediate (A : Data) (p : 0 < s) (h : s < t) :
    ∃ r ∈ Ioo s t, two A s t = estimate A r := by
  obtain ⟨r,u,v⟩ := exists_hasDerivAt_eq_slope _ (fun x => -estimate A x) h
    (fun x b => (log_diff A (p.trans_le b.1)).continuousAt.continuousWithinAt)
    (fun x b => log_diff A (p.trans b.1))
  refine ⟨r,u,?_⟩
  rw [two,← neg_sub,neg_div,← v,neg_neg]

theorem bracket (d : Sixth A) (a : MassUV.Law (scalar A) μ) (p : 0 < s) (h : s < t) :
    estimate A t < two A s t ∧ two A s t < estimate A s := by
  obtain ⟨r,b,j⟩ := intermediate A p h
  have w := p.trans b.1
  rw [j]
  exact ⟨decreasing d a w (w.trans b.2) b.2,decreasing d a p w b.1⟩

theorem chain (d : Sixth A) (a : MassUV.Law (scalar A) μ) (p : 0 < s) (h : s < t)
    (q : t < u) : two A t u < two A s u ∧ two A s u < two A s t := by
  have w := (bracket d a (p.trans h) q).2.trans (bracket d a p h).1
  have e := (sub_pos.mpr (h.trans q))
  have g : (u-s)*two A s u = (t-s)*two A s t + (u-t)*two A t u := by
    rw [two,two,two,mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ (sub_pos.mpr h).ne',
      mul_div_cancel₀ _ (sub_pos.mpr q).ne']
    ring
  constructor
  · apply lt_of_mul_lt_mul_left _ e.le
    rw [g]
    linarith only [mul_lt_mul_of_pos_left w (sub_pos.mpr h)]
  apply lt_of_mul_lt_mul_left _ e.le
  rw [g]
  linarith only [mul_lt_mul_of_pos_left w (sub_pos.mpr q)]

theorem later (d : Sixth A) (a : MassUV.Law (scalar A) μ) (p : 0 < s)
    (h : s < t) (q : u < v) (i : s ≤ u) (j : t ≤ v) (b : s < u ∨ t < v) :
    two A u v < two A s t := by
  rcases i.eq_or_lt with rfl|i
  · exact (chain d a p h (b.resolve_left (lt_irrefl _))).2
  have w := (chain d a p i q).1
  rcases j.eq_or_lt with rfl|j
  · exact w
  exact w.trans (chain d a p h j).2

theorem two_limit (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    {ι : Type*} {l : Filter ι} {S T : ι → ℝ} (w : Tendsto S l atTop)
    (h : ∀ᶠ i in l, S i < T i) :
    Tendsto (fun i => two A (S i) (T i)) l (𝓝 A.rate) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((estimate_limit A).comp w)
  · filter_upwards [w.eventually (eventually_gt_atTop 0),h] with _ p q
    exact ((estimate_bounds d a (p.trans q)).1.trans (bracket d a p q).1).le
  filter_upwards [w.eventually (eventually_gt_atTop 0),h] with _ p q
  exact (bracket d a p q).2.le

end
end Theory.DampedRadial
