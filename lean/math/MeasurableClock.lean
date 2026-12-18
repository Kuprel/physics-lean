import math.ModelOperations

/-!
# From measurable probabilities to continuous time evolution

On a finite-dimensional state span, a group of reversible changes
with Borel-measurable test probabilities has continuous readings.
-/
namespace Theory
noncomputable section
open Set Metric Topology MeasureTheory ModelOperations
open scoped Pointwise

namespace Clock

/-- Times at which a finite list of measurable readings is nearly
constant include a measurable set of positive measure. Differences
of such times therefore cover a neighborhood of zero. -/
theorem small_differences {ι : Type*} [Fintype ι] (r : ℝ → ι → ℝ)
    (meas : ∀ i, Measurable fun t => r t i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∃ u v : ℝ, u - v = h ∧ ∑ i, |r u i - r v i| < ε := by
  let size := fun w : ι → ℝ => ∑ i, |w i|
  have c : Continuous size := by unfold size; fun_prop
  obtain ⟨δ,hδ,close⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0)) ε hε
  let center := TopologicalSpace.denseSeq (ι → ℝ)
  let S := fun i => r ⁻¹' ball (center i) (δ / 2)
  have cover : ⋃ i, S i = univ := by
    refine eq_univ_of_forall fun t => ?_
    exact mem_iUnion.mpr (Metric.denseRange_iff.mp
      (TopologicalSpace.denseRange_denseSeq (ι → ℝ)) (r t) (δ / 2) (by positivity))
  obtain ⟨i,pos⟩ : ∃ i, 0 < volume (S i) := by
    by_contra! h
    have z : volume (⋃ i, S i) = 0 := measure_iUnion_null_iff.mpr fun i => nonpos_iff_eq_zero.mp (h i)
    rw [cover] at z
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' z
  have hm : MeasurableSet (S i) := (measurable_pi_lambda _ meas) measurableSet_ball
  filter_upwards [Measure.sub_mem_nhds_zero_of_addHaar_pos volume (S i) hm pos] with h hh
  obtain ⟨u,hu,v,hv,eq⟩ := Set.mem_sub.mp hh
  refine ⟨u,v,eq,?_⟩
  have near : dist (r u - r v) 0 < δ := by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_le_of_lt (dist_triangle_right _ _ (center i))
      (by simpa using add_lt_add (mem_ball.mp hu) (mem_ball.mp hv))
  have small := close near
  rw [Real.dist_eq, show size 0 = 0 by simp [size], sub_zero] at small
  exact (le_abs_self _).trans_lt small

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

/-- Evaluate a reversible change on its original state span. -/
def operator : O.changesˣ →* Module.End ℝ V :=
  O.changes.subtype.comp (Units.coeHom _)

theorem allowed (g : O.changesˣ) : operator O g ∈ O.changes := g.val.property

/-- Tomography passes Borel measurability from the actual tests to
the coefficients of any linear coordinate system. -/
theorem measured_dual {y : ℝ → V} (span : Submodule.span ℝ O.effects = ⊤)
    (meas : ∀ e ∈ O.effects, Measurable fun t => e (y t)) (f : Module.Dual ℝ V) :
    Measurable fun t => f (y t) := by
  have hf : f ∈ Submodule.span ℝ O.effects := by rw [span]; trivial
  induction hf using Submodule.span_induction with
  | mem e he => exact meas e he
  | zero => exact measurable_const
  | add f g _ _ h k => exact h.add k
  | smul a f _ h => exact measurable_const.mul h

/-- Bilinearity extends a finite array of measurable readings to the
whole space in both arguments. No group law is needed. -/
theorem measurable_of_spanning (g : ℝ → Module.End ℝ V) {P : Finset V}
    {T : Finset (Module.Dual ℝ V)}
    (sp : Submodule.span ℝ (P : Set V) = ⊤)
    (st : Submodule.span ℝ (T : Set (Module.Dual ℝ V)) = ⊤)
    (meas : ∀ x ∈ P, ∀ e ∈ T, Measurable fun t => e (g t x)) (x : V) (e : Module.Dual ℝ V) :
    Measurable fun t => e (g t x) := by
  have hx : x ∈ Submodule.span ℝ (P : Set V) := by rw [sp]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    have he : e ∈ Submodule.span ℝ (T : Set (Module.Dual ℝ V)) := by rw [st]; trivial
    induction he using Submodule.span_induction with
    | mem f hf => exact meas y hy f hf
    | zero => exact measurable_const
    | add f h _ _ hf hh => exact hf.add hh
    | smul a f _ hf => exact measurable_const.mul hf
  | zero => simp only [map_zero]; exact measurable_const
  | add y z _ _ hy hz => simp only [map_add]; exact hy.add hz
  | smul a y _ hy => simp only [map_smul, smul_eq_mul]; exact measurable_const.mul hy

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) (physical : ∀ i, b i ∈ O.states)

include physical in
/-- A basis of actual preparations bounds every test uniformly, even
after an arbitrary allowed change. -/
theorem test_bound (g : O.changesˣ) {e : Module.Dual ℝ V} (he : e ∈ O.effects) (x y : V) :
    |e (operator O g x) - e (operator O g y)| ≤ ∑ i, |b.repr x i - b.repr y i| := by
  rw [← map_sub, ← map_sub, ← b.sum_repr (x - y), map_sum, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := O.valid e he (moves O (allowed O g) (physical i))
  rw [map_smul, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg h.1, map_sub]
  exact mul_le_of_le_one_right (abs_nonneg _) h.2

include physical in
/-- No topology on device names is needed. Compare the changes at u and
v after the same change at t - v. The bound is independent of v. -/
theorem continuous_readings (span : Submodule.span ℝ O.effects = ⊤) (g : ℝ → O.changesˣ)
    (law : ∀ s t, g (s + t) = g s * g t) (x : V)
    (meas : ∀ e ∈ O.effects, Measurable fun t => e (operator O (g t) x))
    {e : Module.Dual ℝ V} (he : e ∈ O.effects) :
    Continuous fun t => e (operator O (g t) x) := by
  let r := fun t i => b.repr (operator O (g t) x) i
  have mr : ∀ i, Measurable fun t => r t i := fun i => measured_dual O span meas (b.coord i)
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have sub : Filter.Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (Filter.tendsto_id (x := 𝓝 t)).sub (tendsto_const_nhds (x := t))
  filter_upwards [sub.eventually (small_differences r mr hε)] with s hs
  obtain ⟨u,v,eq,close⟩ := hs
  have apply (a c) : operator O (g (a + c)) x = operator O (g a) (operator O (g c) x) := by
    rw [law, map_mul]; rfl
  have left : operator O (g s) x = operator O (g (t - v)) (operator O (g u) x) := by
    rw [← apply, show t - v + u = s by linarith]
  have right : operator O (g t) x = operator O (g (t - v)) (operator O (g v) x) := by
    rw [← apply, sub_add_cancel]
  rw [Real.dist_eq, left, right]
  exact (test_bound O b physical _ he _ _).trans_lt close

end Clock
end
end Theory
