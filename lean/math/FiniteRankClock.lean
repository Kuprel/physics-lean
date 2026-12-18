import math.FiniteClock

/-!
# A measurable finite-rank stationary kernel has continuous readings

The scalar output can be studied even when many underlying states
are indistinguishable. Only the translates of that one output need
a finite-dimensional span. No coordinates on the device need be
measurable.
-/
namespace Theory.Clock
open Filter Topology Set Submodule ModelOperations PartOnePremises
noncomputable section

/-- A bounded measurable function with finite-dimensional translate
span is uniformly continuous. The basis can be chosen among actual
translates, so its sup bound costs no unknown change-of-basis factor. -/
theorem uniform_of_translates (f : ℝ → ℝ) (bound : ∀ t, |f t| ≤ 1)
    (meas : Measurable f)
    (rank : FiniteDimensional ℝ (span ℝ (range fun s t => f (t+s)))) :
    UniformContinuous f := by
  classical
  let W := span ℝ (range fun s t => f (t+s))
  let _ : FiniteDimensional ℝ W := rank
  let shift : ℝ → W := fun s => ⟨fun t => f (t+s), subset_span ⟨s, rfl⟩⟩
  have full : span ℝ (range shift) = ⊤ := by
    apply Submodule.map_injective_of_injective W.subtype_injective
    rw [map_subtype_top, ← span_image, ← Set.range_comp]
    rfl
  let ev (t : ℝ) : Module.Dual ℝ W := (LinearMap.proj t).comp W.subtype
  have dual : span ℝ (range ev) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    obtain ⟨x, rfl⟩ := (Module.evalEquiv ℝ W).surjective φ
    have hz : x = 0 := Subtype.ext (funext fun t =>
      (Submodule.mem_dualAnnihilator _).mp hφ (ev t) (subset_span (mem_range_self _)))
    rw [hz, map_zero]
  have readings (p : Module.Dual ℝ W) : Measurable (fun s => p (shift s)) := by
    have hp : p ∈ span ℝ (range ev) := by rw [dual]; trivial
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨t, rfl⟩ := hp
      exact meas.comp (measurable_const.add measurable_id)
    | zero => exact measurable_const
    | add _ _ _ _ ha hb => exact ha.add hb
    | smul _ _ _ ha => exact measurable_const.mul ha
  obtain ⟨b, hb, sb, lin⟩ := exists_fun_fin_finrank_span_eq ℝ (range shift)
  let B := Module.Basis.mk lin (show ⊤ ≤ span ℝ (range b) by rw [sb, full])
  have basis_bound (i) (t) : |ev t (B i)| ≤ 1 := by
    have hi : B i ∈ range shift := by simpa [B] using hb i
    obtain ⟨s, hs⟩ := hi
    rw [← hs]
    exact bound (t+s)
  let r := fun s i => B.repr (shift s) i
  have mr : ∀ i, Measurable fun s => r s i := fun i => readings (B.coord i)
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hd, near⟩ := Metric.mem_nhds_iff.mp (small_differences r mr hε)
  refine ⟨δ, hd, fun a b hab => ?_⟩
  obtain ⟨u, v, eq, close⟩ := near (show a-b ∈ Metric.ball (0:ℝ) δ by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hab)
  have hz : f a - f b = ev (b-v) (shift u - shift v) := by
    change _ = f (b-v+u) - f (b-v+v)
    rw [show b-v+u = a by linarith, sub_add_cancel]
  rw [Real.dist_eq, hz, ← B.sum_repr (shift u - shift v), map_sum]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)) close
  intro i _
  rw [map_smul, smul_eq_mul, abs_mul, map_sub]
  exact mul_le_of_le_one_right (abs_nonneg _) (basis_bound _ _)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A finite-dimensional bilinear factorization supplies the rank bound.
Neither of the individual factors needs a topology. -/
theorem uniform_of_factorization (f : ℝ → ℝ) (bound : ∀ t, |f t| ≤ 1)
    (meas : Measurable f) (r : ℝ → Module.Dual ℝ V) (x : ℝ → V)
    (factor : ∀ s t, f (t+s) = r t (x s)) : UniformContinuous f := by
  apply uniform_of_translates f bound meas
  apply finiteDimensional_of_le (S₂ := LinearMap.range (LinearMap.pi r))
  apply span_le.mpr
  rintro _ ⟨s, rfl⟩
  exact ⟨x s, funext fun t => (factor s t).symm⟩

variable {O : Operations V} (D : ℝ → O.changesˣ)

/-- A single preparation and a single effect suffice for their own
continuity. The interval relation is only tested on that pair. -/
theorem uniform_probability (x : V) (hx : x ∈ O.states) (e : Module.Dual ℝ V)
    (he : e ∈ O.effects)
    (same : ∀ a b s, e (operator O (interval D (a+s) (b+s)) x) =
      e (operator O (interval D a b) x))
    (meas : Measurable fun t => e (operator O (interval D 0 t) x)) :
    UniformContinuous fun t => e (operator O (interval D 0 t) x) := by
  refine uniform_of_factorization _ (fun t => ?_) meas
    (fun t => e.comp (operator O (D t))) (fun s => operator O ((D (-s))⁻¹) x) ?_
  · have valid := O.valid e he (moves O (allowed O (interval D 0 t)) hx)
    exact (abs_of_nonneg valid.1).trans_le valid.2
  · intro s t
    have h := same (-s) t s
    simp only [neg_add_cancel, interval, map_mul] at h
    simp only [interval, map_mul]
    exact h

omit [FiniteDimensional ℝ V] in
/-- Test comparisons identify intervals on the preparation set as
soon as the available tests distinguish those preparations. -/
theorem shift_states
    (sep : ∀ x ∈ O.states, ∀ y ∈ O.states, (∀ e ∈ O.effects, e x = e y) → x = y)
    (same : ∀ i j t e, readings D i t e = readings D j t e)
    (a b s : ℝ) (x : V) (hx : x ∈ O.states) :
    operator O (interval D (a+s) (b+s)) x = operator O (interval D a b) x := by
  refine sep _ (moves O (allowed _ _) hx) _ (moves O (allowed _ _) hx) ?_
  intro e he
  simpa only [readings, add_zero] using! same s 0 (a,b) (⟨x,hx⟩,⟨e,he⟩)

omit [FiniteDimensional ℝ V] in
theorem shift_of_span (sp : span ℝ O.states = ⊤)
    (sep : ∀ x ∈ O.states, ∀ y ∈ O.states, (∀ e ∈ O.effects, e x = e y) → x = y)
    (same : ∀ i j t e, readings D i t e = readings D j t e) : TimeShift (interval D) := by
  intro a b s
  apply Units.ext
  apply Subtype.ext
  exact LinearMap.ext_on sp (shift_states D sep same a b s)

theorem uniform_readings (same : ∀ i j t e, readings D i t e = readings D j t e)
    (meas : ∀ x ∈ O.states, ∀ e ∈ O.effects,
      Measurable fun t => e (operator O (interval D 0 t) x)) :
    ∀ x ∈ O.states, ∀ e ∈ O.effects,
      UniformContinuous fun t => e (operator O (interval D 0 t) x) := by
  intro x hx e he
  refine uniform_probability D x hx e he ?_ (meas x hx e he)
  intro a b s
  simpa only [readings, add_zero] using! same s 0 (a,b) (⟨x,hx⟩,⟨e,he⟩)

theorem finite_law (sp : span ℝ O.states = ⊤)
    (sep : ∀ x ∈ O.states, ∀ y ∈ O.states, (∀ e ∈ O.effects, e x = e y) → x = y)
    (same : ∀ i j t e, readings D i t e = readings D j t e)
    (meas : ∀ x ∈ O.states, ∀ e ∈ O.effects,
      Measurable fun t => e (operator O (interval D 0 t) x)) :
    TimeShift (interval D) ∧ interval D 0 0 = 1 ∧
    (∀ s t, interval D 0 (s + t) = interval D 0 s * interval D 0 t) ∧
    ∀ x ∈ O.states, ∀ e ∈ O.effects,
      UniformContinuous fun t => e (operator O (interval D 0 t) x) := by
  have shift := shift_of_span D sp sep same
  exact ⟨shift, by simp [interval], group_law_of_TimeShift _ (compose D) shift,
    uniform_readings D same meas⟩

end
end Theory.Clock
