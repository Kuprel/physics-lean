import math.FiniteRankClock

/-!
# A reversible phase with a nonmeasurable interference probability

An additive time parameter can be invisible at every rational time yet
reverse the two paths at √2. Even a bounded, periodic probability for a
two-path experiment then fails to be Borel measurable. This separates
the measurability requirement from reversibility and from normalization.
-/

namespace Theory.Clock
noncomputable section
open Real Filter Topology Set

/-- A rational-linear time parameter with two prescribed readings. -/
theorem irregular_time :
    ∃ f : ℝ →ₗ[ℚ] ℝ, (∀ q : ℚ, f q = 0) ∧ f (√2) = π := by
  have h : √2 ∉ Submodule.span ℚ ({(1:ℝ)} : Set ℝ) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q,hq⟩
    exact irrational_sqrt_two.ne_rat q (by simpa using hq.symm)
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_notMem h
  let G : ℝ →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ).comp g
  have gn : G (√2) ≠ 0 := by simpa [G] using hg
  refine ⟨(π / G (√2)) • G,?_,?_⟩
  · intro q
    have hq : (q : ℝ) ∈ Submodule.span ℚ ({(1:ℝ)} : Set ℝ) :=
      Submodule.mem_span_singleton.mpr ⟨q,by simp⟩
    have z : g q = 0 := hk hq
    simp [G,z]
  · simp [div_mul_cancel₀ _ gn]

def fringe (f : ℝ → ℝ) (t : ℝ) := (1 + cos (f t))/2

theorem fringe_range (f : ℝ → ℝ) (t : ℝ) : fringe f t ∈ Icc (0:ℝ) 1 := by
  unfold fringe
  constructor <;> linarith [neg_one_le_cos (f t),cos_le_one (f t)]

/-- An additive phase cannot hide a discontinuity behind a measurable
cosine. The two translated coordinates give the rank bound. -/
theorem fringe_continuous_cos {f : ℝ →ₗ[ℚ] ℝ} (h : Measurable (fringe f)) :
    Continuous (fun t => cos (f t)) := by
  have mc : Measurable (fun t => cos (f t)) := by
    have eq : (fun t => cos (f t)) = (fun t => 2*fringe f t-1) := by
      ext t
      unfold fringe
      ring
    rw [eq]
    exact (measurable_const.mul h).sub measurable_const
  let row (t : ℝ) : Module.Dual ℝ (ℝ × ℝ) :=
    cos (f t) • LinearMap.fst ℝ ℝ ℝ - sin (f t) • LinearMap.snd ℝ ℝ ℝ
  refine (uniform_of_factorization (fun t => cos (f t))
    (fun _ => abs_cos_le_one _) mc row (fun t => (cos (f t), sin (f t))) ?_).continuous
  intro s t
  rw [map_add, cos_add]
  rfl

theorem fringe_continuous_sin {f : ℝ →ₗ[ℚ] ℝ} (h : Measurable (fringe f)) :
    Continuous (fun t => sin (f t)) := by
  have mc := fringe_continuous_cos h
  by_cases hz : ∀ t, sin (f t) = 0
  · simp only [hz]
    exact continuous_const
  push Not at hz
  obtain ⟨u, hu⟩ := hz
  have eq : (fun t => sin (f t)) =
      fun t => (cos (f t) * cos (f u) - cos (f (t+u))) / sin (f u) := by
    funext t
    rw [map_add, cos_add, sub_sub_cancel, mul_div_cancel_right₀ _ hu]
  rw [eq]
  exact ((mc.mul continuous_const).sub (mc.comp (continuous_id.add continuous_const))).div_const _

/-- For an additive phase, a single measurable binary probability forces
a constant angular velocity. This recovers the unwrapped phase itself. -/
theorem fringe_iff (f : ℝ →ₗ[ℚ] ℝ) :
    Measurable (fringe f) ↔ ∀ x : ℝ, f x = x * f 1 := by
  constructor
  · intro h
    have ms := fringe_continuous_sin h
    have scale (x t : ℝ) : sin (t * f x) = sin (f (t*x)) := by
      refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on t
        (isClosed_eq (continuous_sin.comp (continuous_id.mul continuous_const))
          (ms.comp (continuous_id.mul continuous_const))) ?_
      intro q
      change sin ((q : ℝ) * f x) = sin (f ((q : ℝ) * x))
      simpa only [Rat.smul_def, smul_eq_mul] using congrArg sin (map_smul f q x).symm
    have linear (x : ℝ) : sin (f x) = sin (x * f 1) := by simpa using (scale 1 x).symm
    have d (a : ℝ) : HasDerivAt (fun t : ℝ => sin (t*a)) a 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a).sin
    intro x
    have eq : (fun t : ℝ => sin (t * f x)) = (fun t => sin (t * (x * f 1))) :=
      funext fun t => by rw [scale, linear, mul_assoc]
    have dx := d (f x)
    rw [eq] at dx
    exact dx.unique (d _)
  · intro h
    have eq : fringe f = (fun t => (1 + cos (t * f 1)) / 2) := by
      funext t
      rw [fringe, h t]
    rw [eq]
    exact Continuous.measurable (by fun_prop)

theorem fringe_not_measurable {f : ℝ →ₗ[ℚ] ℝ} (q : ∀ r : ℚ, f r = 0)
    (flip : f (√2) = π) : ¬ Measurable (fringe f) := by
  intro h
  have z : f 1 = 0 := by simpa using q 1
  have bad := (fringe_iff f).mp h (√2)
  rw [flip, z, mul_zero] at bad
  exact pi_ne_zero bad

theorem periodic_counterexample :
    ∃ f : ℝ →ₗ[ℚ] ℝ, Function.Periodic (fringe f) 1 ∧
      (∀ q : ℚ, fringe f q = 1) ∧ fringe f (√2) = 0 ∧ ¬ Measurable (fringe f) := by
  obtain ⟨f,q,flip⟩ := irregular_time
  refine ⟨f,?_,?_,?_,fringe_not_measurable q flip⟩
  · have z : f 1 = 0 := by simpa using q 1
    intro t
    simp [fringe,z]
  · intro a
    norm_num [fringe,q]
  · simp [fringe,flip]

end
end Theory.Clock
