import math.HalfPlaneIdentity
import math.WilsonBoundary
import math.WilsonFrequency

/-!
# An analytic ray is determined by its distributional boundary

Testing a wave on a line in the time tube gives a holomorphic function
of the complex displacement. For the limit on the edge both the height
and the translation of the Schwartz test may vary. Uniform boundedness
on the joint test space controls this second change. Uniqueness then
needs equality only on the translates of the specific test in question.
-/
namespace Theory.TemperedRay
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology SchwartzMoves HalfPlaneIdentity
open scoped SchwartzMap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem moving {L : ℕ → 𝓢(X,ℂ) →L[ℝ] ℂ} {S : 𝓢(X,ℂ) → ℂ}
    (h : ∀ g, Tendsto (fun n => L n g) atTop (𝓝 (S g)))
    {f : ℕ → 𝓢(X,ℂ)} {g : 𝓢(X,ℂ)} (e : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => L n (f n)) atTop (𝓝 (S g)) := by
  obtain ⟨p,c,b⟩ := WilsonBoundary.uniform h
  have a : Tendsto (fun n => p (f n - g)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (c.tendsto (g-g)).comp (e.sub tendsto_const_nhds)
  have u : Tendsto (fun n => L n (f n - g)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => b _ _) a
  simpa using u.add (h g)

variable [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

structure Law (W : ℝ → X → ℂ) (v : X) (S : 𝓢(X,ℂ) → ℂ) : Prop where
  regular : ∀ r, 0 < r → Continuous (W r)
  strip : ∀ u : ℝ, 0 < u → ∃ A : ℝ, ∀ r ≥ u, ∀ x, ‖W r x‖ ≤ A
  analytic : ∀ x, ∀ z ∈ above, DifferentiableAt ℂ (fun w : ℂ => W w.im (x + w.re • v)) z
  edge : ∀ f : 𝓢(X,ℂ), Tendsto (fun r : ℝ => ∫ x, W r x * f x) (𝓝[>] 0) (𝓝 (S f))

variable {W Z : ℝ → X → ℂ} {v : X} {S T : 𝓢(X,ℂ) → ℂ}

def pair (W : ℝ → X → ℂ) (v : X) (f : 𝓢(X,ℂ)) (z : ℂ) :=
  ∫ x, W z.im (x + z.re • v) * f x

omit [FiniteDimensional ℝ X] in
theorem translate (f : 𝓢(X,ℂ)) (z : ℂ) :
    pair W v f z = ∫ x, W z.im x * move (z.re • v) f x := by
  rw [← integral_add_right_eq_self _ (z.re • v)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change _ = W z.im (x + z.re • v) * f (x + z.re • v - z.re • v)
    rw [add_sub_cancel_right]

theorem Law.tested (h : Law W v S) (f : 𝓢(X,ℂ)) :
    DifferentiableOn ℂ (pair W v f) above := by
  intro z hz
  have a : 0 < z.im := hz
  let U := {w : ℂ | z.im / 2 < w.im}
  have k : U ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (half_lt_self a)
  obtain ⟨A,b⟩ := h.strip _ (half_pos a)
  have p (w : ℂ) (hw : w ∈ U) : 0 < w.im := (half_pos a).trans hw
  refine (WilsonFrequency.analytic_integral
    (F := fun w x => W w.im (x + w.re • v) * f x) k ?_ ?_
    (f.integrable.norm.const_mul A) ?_).differentiableWithinAt
  · intro w hw
    exact (((h.regular _ (p w hw)).comp (continuous_id'.add continuous_const)).mul
      f.continuous).aestronglyMeasurable
  · exact fun x w hw => (h.analytic x w (p w hw)).mul_const _
  intro x w hw
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (b _ (le_of_lt hw) _) (norm_nonneg _)

theorem Law.sequence (h : Law W v S) (f : 𝓢(X,ℂ)) {z : ℕ → ℂ}
    (a : ∀ n, 0 < (z n).im) {w : ℂ} (b : Tendsto z atTop (𝓝 w)) (k : w.im = 0) :
    Tendsto (fun n => pair W v f (z n)) atTop (𝓝 (S (move (w.re • v) f))) := by
  have e (n) : ∃ A, ∀ x, ‖W (z n).im x‖ ≤ A := by
    obtain ⟨A,g⟩ := h.strip _ (a n)
    exact ⟨A,g _ le_rfl⟩
  choose L l using fun n => WilsonBoundary.density (h.regular _ (a n)) (e n)
  have t : Tendsto (fun n => (z n).im) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa only [k,Function.comp_def] using (Complex.continuous_im.tendsto w).comp b,
      Eventually.of_forall a⟩
  have m (g : 𝓢(X,ℂ)) : Tendsto (fun n => L n g) atTop (𝓝 (S g)) :=
    ((h.edge g).comp t).congr fun n => (l n _).symm
  have c := (orbit f).tendsto (w.re • v)
  refine (moving m (c.comp (((Complex.continuous_re.tendsto w).comp b).smul
    (tendsto_const_nhds (x := v))))).congr ?_
  exact fun n => (l n _).trans (translate f (z n)).symm

theorem Law.boundary (h : Law W v S) (f : 𝓢(X,ℂ)) (w : ℂ) (k : w.im = 0) :
    Tendsto (pair W v f) (𝓝[above] w) (𝓝 (S (move (w.re • v) f))) := by
  rw [tendsto_iff_seq_tendsto]
  intro z t
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (eventually_mem_set.mpr self_mem_nhdsWithin))
  apply (tendsto_add_atTop_iff_nat N).mp
  exact h.sequence f (z := fun n => z (n+N)) (fun n => hN _ (Nat.le_add_left N n))
    ((tendsto_add_atTop_iff_nat N).mpr (t.mono_right nhdsWithin_le_nhds)) k

theorem recover (h : Law W v S) (k : Law Z v T) (f : 𝓢(X,ℂ))
    (e : ∀ t : ℝ, S (move (t • v) f) = T (move (t • v) f)) {r : ℝ} (p : 0 < r) :
    (∫ x, W r x * f x) = ∫ x, Z r x * f x := by
  have u := HalfPlaneIdentity.unique ((h.tested f).sub (k.tested f)) (by
    intro w a
    have b := (h.boundary f w a).sub (k.boundary f w a)
    rw [e,sub_self] at b
    exact b)
  have b : pair W v f ⟨0,r⟩ - pair Z v f ⟨0,r⟩ = 0 := u (show (⟨0,r⟩ : ℂ) ∈ above from p)
  simpa [pair] using sub_eq_zero.mp b

end
end Theory.TemperedRay
