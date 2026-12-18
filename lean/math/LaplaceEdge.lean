import math.PressureMass

/-!
# Which mass a Euclidean correlator measures

The lowest energy with nonzero overlap need not be attained. There may
be infinitely many lower levels of weight zero. The mass is exactly the
infimum over the visible spectrum. Upper and lower estimates also hold
at finite separation.
-/

namespace Theory.LaplacePressure
noncomputable section
open PressureSlope Filter Topology Real Set

variable {ι : Type*} {w E : ι → ℝ} {p : ℝ → ℝ} {m t x : ℝ}

def visible (w E : ι → ℝ) := E '' {i | 0 < w i}

theorem Data.single (h : Data w E p) (ht : 0 < t) {i : ι} (hi : 0 < w i) :
    log (w i) - E i*t ≤ p t := by
  have a := (h.sum _ ht).summable.le_tsum i (fun j _ =>
    mul_nonneg (h.nonneg j) (exp_pos _).le)
  rw [(h.sum _ ht).tsum_eq,term] at a
  have l := log_le_log (mul_pos hi (exp_pos _)) a
  rw [log_mul hi.ne' (exp_pos _).ne',log_exp,log_exp] at l
  linarith

theorem Data.floor (h : Data w E p) (low : m ∈ lowerBounds (visible w E))
    (ht : 0 < t) : m ≤ mean w E t := by
  have v (i : ι) : m * term w E t i ≤ E i * term w E t i := by
    rcases (h.nonneg i).eq_or_lt with z|hi
    · simp [term,← z]
    exact mul_le_mul_of_nonneg_right (low ⟨i,hi,rfl⟩) (mul_pos hi (exp_pos _)).le
  exact le_of_mul_le_mul_right (hasSum_le v ((h.sum t ht).mul_left m) (h.moment ht)) (exp_pos _)

/-- A trial level bounds the effective mass above. A reference trace
at `x` and a known spectral floor bound it below. -/
theorem Data.bracket (h : Data w E p) (low : m ∈ lowerBounds (visible w E))
    (hx : 0 < x) (xt : x ≤ t) {i : ι} (hi : 0 < w i) :
    m - (p x + m*x)/t ≤ -p t / t ∧ -p t / t ≤ E i - log (w i)/t := by
  have pos := hx.trans_le xt
  constructor
  · rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith [h.energy.upper (fun _ => h.floor low) hx xt]
  · rw [div_le_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith [h.single pos hi]

/-- The measured mass, the spectral edge seen by the observable and
the low-temperature mean energy are the same number. -/
theorem Data.edge (h : Data w E p) (hm : IsGLB (visible w E) m) :
    Tendsto (fun t => -p t / t) atTop (𝓝 m) ∧ Tendsto (mean w E) atTop (𝓝 m) := by
  suffices v : Tendsto (mean w E) atTop (𝓝 m) from ⟨h.energy.mass.mpr v,v⟩
  apply h.energy.threshold (fun _ => h.floor hm.1)
  intro r hr
  obtain ⟨i,hi,ir⟩ : ∃ i, 0 < w i ∧ E i < r := by
    by_contra! h'
    apply hr.not_ge
    apply hm.2
    rintro _ ⟨i,hi,rfl⟩
    exact h' i hi
  refine ⟨log (w i),Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ir.le ht.le) _) (h.single ht hi)

/-- An exponential upper envelope, even along an unbounded sequence of
times, excludes every lighter level with nonzero overlap. -/
theorem Data.decay_iff (h : Data w E p) :
    (∃ C, ∃ᶠ t in atTop, p t ≤ C - m*t) ↔ m ∈ lowerBounds (visible w E) := by
  refine ⟨?_,fun low => h.energy.sparse.mpr (fun _ => h.floor low)⟩
  rintro ⟨C,hC⟩ _ ⟨i,hi,rfl⟩
  by_contra! lt
  obtain ⟨t,ht,t0,tb⟩ := (hC.and_eventually
    ((eventually_gt_atTop 0).and (eventually_gt_atTop ((C-log (w i))/(m-E i))))).exists
  linarith [(div_lt_iff₀ (sub_pos.mpr lt)).mp tb,h.single t0 hi]

end
end Theory.LaplacePressure
