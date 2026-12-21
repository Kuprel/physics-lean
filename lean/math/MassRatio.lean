import math.MassPole

/-!
# Exact exponential accuracy after division by the single-pole kernel

The scale multiplying the exponential depends on both mass and time.
Keeping it in the denominator allows an error exponential in the exact
invariant-mass gap. There is no loss in the exponent.
-/
namespace Theory.MassProfile
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Real

def ratio (μ : Measure ℝ) (m : ℝ) (n : ℕ) := scaled μ m n / profile m (step n)
def fits (μ : Measure ℝ) (m η w C : ℝ) (n : ℕ) :=
  |ratio μ m n - w| ≤ C*exp (-η*(n+1:ℝ))

variable {μ : Measure ℝ} {m η w C : ℝ}

theorem profile_pos (m : ℝ) (n : ℕ) : 0 < profile m (step n) :=
  pos (step_pos n).le (step_le n) (.inl (step_pos n))

theorem limit (h : finite μ) (s : μ (Iio m) = 0) (p : 0 < m) :
    Tendsto (ratio μ m) atTop (𝓝 (μ.real {m})) := by
  have a : 0 < profile m 0 := pos le_rfl zero_le_one (.inr p)
  simpa only [mul_div_cancel_right₀ _ a.ne'] using!
    (residue h s).div (at_infinity m) a.ne'

theorem fit_iff (h : finite μ) (m η C : ℝ) (n : ℕ) :
    fits μ m η (μ.real {m}) C n ↔
      scaled (μ.restrict {m}ᶜ) (m+η) n ≤ C * profile m (step n) := by
  have b : 0 ≤ scaled (μ.restrict {m}ᶜ) m n := integral_nonneg fun _ => (term_pos _ _ _).le
  have a := profile_pos m n
  rw [fits,ratio,div_sub' a.ne',mul_comm (profile m (step n)) (μ.real {m}),subtract h,abs_of_nonneg (div_nonneg b a.le),
    div_le_iff₀ a,shift,neg_mul,exp_neg]
  rw [mul_right_comm C,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm (scaled _ _ _)]

theorem identify (h : finite μ) (p : 0 < m) (d : 0 < η) (a : 0 < w) (c : 0 < C)
    (b : ∃ᶠ n in atTop, fits μ m η w C n) :
    μ (Iio m) = 0 ∧ μ.real {m} = w ∧ μ (Ioo m (m+η)) = 0 := by
  have s : μ (Iio m) = 0 := by
    apply edge (C := (w+C)*profile m 1) h
    refine b.mono fun n e => ?_
    have y : C * exp (-η*(n+1:ℝ)) ≤ C := mul_le_of_le_one_right c.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.le) (by positivity)))
    have q := le_trans (abs_le.mp e).2 y
    have g : ratio μ m n ≤ w+C := by linarith only [q]
    exact ((div_le_iff₀ (profile_pos _ _)).mp g).trans
      (mul_le_mul_of_nonneg_left (monotone _ (step_le _) le_rfl) (by positivity))
  have r : μ.real {m} = w := by
    have j := le_of_tendsto_of_tendsto_of_frequently ((limit h s p).sub_const w).abs
      ((MassLaplace.decay (neg_neg_of_pos d)).const_mul C) b
    rw [mul_zero] at j
    exact sub_eq_zero.mp (abs_nonpos_iff.mp j)
  refine ⟨s,r,(MassLaplace.gap_iff s).mpr ?_⟩
  subst w
  apply edge (C := C*profile m 1) (h.restrict _)
  exact b.mono fun n e => ((fit_iff h m η C n).mp e).trans
    (mul_le_mul_of_nonneg_left (monotone _ (step_le _) le_rfl) c.le)

theorem all_samples (h : finite μ) (p : 0 < m) (g : MassLaplace.isolated μ m η) :
    0 < μ.real {m} ∧ ∃ C, 0 < C ∧ ∀ n, fits μ m η (μ.real {m}) C n := by
  obtain ⟨a,b,s,z⟩ := g
  let B := scaled (μ.restrict {m}ᶜ) (m+η) 0
  have y : 0 ≤ B := integral_nonneg fun _ => (term_pos _ _ _).le
  have k : 0 < profile m 0 := pos le_rfl zero_le_one (.inr p)
  have q : 0 < (B+1)/profile m 0 := by positivity
  refine ⟨ENNReal.toReal_pos a.ne' b,_,q,fun n => (fit_iff h m η _ n).mpr ?_⟩
  refine (bound (h.restrict _) ((MassLaplace.gap_iff s).mp z) n).trans ?_
  refine (le_add_of_nonneg_right (a := B) zero_le_one).trans ?_
  exact (div_le_iff₀ (profile_pos m n)).mp
    (div_le_div_of_nonneg_left (by positivity) k (monotone _ (step_pos n).le (step_le n)))

theorem criterion (h : finite μ) (p : 0 < m) (d : 0 < η) :
    MassLaplace.isolated μ m η ↔ ∃ w C, 0 < w ∧ 0 < C ∧ ∃ᶠ n in atTop, fits μ m η w C n := by
  constructor
  · intro g
    obtain ⟨a,C,c,b⟩ := all_samples h p g
    exact ⟨_,C,a,c,(Eventually.of_forall b).frequently⟩
  rintro ⟨w,C,a,c,b⟩
  obtain ⟨s,e,g⟩ := identify h p d a c b
  rw [← e] at a
  obtain ⟨u,v⟩ := ENNReal.toReal_pos_iff.mp a
  exact ⟨u,v.ne,s,g⟩

end
end Theory.MassProfile
