import math.ProbabilityClock

/-!
# A clock-free consistency test for unordered probability triples

No order, topology, metric or time assignment is supplied on the event type.
The test constructs a graph in the observable coordinate B/A and checks
its launch, regularity and consistency with the original probabilities.
The last condition allows a continuous global law outside the observations.
-/

namespace Theory.JacobiEvolution.Relational
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

variable {E : Type*}

def coordinates (P : E → Record) := range (fun e => (P e).coordinate)

def profile (P : E → Record) :=
  lookup (fun e => (P e).coordinate) (fun e => 1 / (P e).A)

theorem duration_eq (P : E → Record) (e : E) :
    time P e = duration (profile P) (P e).coordinate := by
  have eq : weight P = fun x => 1 / profile P x ^ 2 := by
    funext x
    unfold weight profile lookup
    by_cases h : ∃ e, (P e).coordinate = x <;> simp [h,one_div]
  rw [time,eq,duration]

/-- Observable conditions. Re-encoding rules out contradictory records
at the same coordinate. The extension concerns only an inferred function. -/
structure Compatible (P : E → Record) : Prop where
  graph : Graph (coordinates P) (profile P)
  reproduce : ∀ e, P e = encode (1 / profile P (P e).coordinate)
    ((P e).coordinate / profile P (P e).coordinate)
  extend : ∃ k : ℝ → ℝ, Continuous k ∧ ∀ x ∈ coordinates P,
    k (duration (profile P) x) = coefficient (profile P) x

variable {P : E → Record} {F : Tidal 1} {τ : E → ℝ}

namespace Describes
variable (h : Describes P F τ)
include h

theorem coord_image : coordinates P = ratio F '' range τ := by
  have e : (fun i => (P i).coordinate) = ratio F ∘ τ := funext h.coordinate
  rw [coordinates,e,range_comp]

theorem positive {t : ℝ} (m : t ∈ range τ) : 0 < A F 0 t := by
  have c : ContinuousOn (A F 0) (range τ) :=
    fun r _ => (rate_A F r).continuousAt.continuousWithinAt
  by_contra! neg
  obtain ⟨u,hu,zero⟩ := h.interval.isPreconnected.intermediate_value m h.launch c
    (show 0 ∈ Icc (A F 0 t) (A F 0 0) from ⟨neg,by simp [A,J,initial F.cont]⟩)
  exact h.regular u hu zero

theorem profile_eq {t : ℝ} (m : t ∈ range τ) :
    profile P (ratio F t) = 1 / A F 0 t := by
  refine lookup_eq ?_ ?_
  · obtain ⟨e,rfl⟩ := m
    exact ⟨e,h.coordinate e⟩
  · intro e he
    have eq := h.ordered.injOn (mem_range_self e) m ((h.coordinate e).symm.trans he)
    rw [h.data,read_A,eq]

private theorem along {f g : ℝ → ℝ} {t d : ℝ} (m : t ∈ range τ)
    (eq : ∀ r ∈ range τ, f (ratio F r) = g r) (dg : HasDerivAt g d t) :
    HasDerivAt f (d * A F 0 t ^ 2) (ratio F t) := by
  let u := Function.invFunOn (ratio F) (range τ)
  have v : u (ratio F t) = t := h.ordered.injOn.leftInvOn_invFunOn m
  have a : ratio F t ∈ ratio F '' range τ := ⟨t,m,rfl⟩
  have r : HasDerivAt (ratio F) (1 / A F 0 t ^ 2) (u (ratio F t)) := by
    rw [v]; exact ratio_rate (h.regular t m)
  have du : HasDerivAt u (A F 0 t ^ 2) (ratio F t) := by
    have e : ∀ᶠ x in 𝓝 (ratio F t), ratio F (u x) = x := by
      filter_upwards [h.image_open.mem_nhds a] with x hx using Function.invFunOn_eq hx
    simpa using HasDerivAt.of_local_left_inverse (h.inverse_cont a) r
      (one_div_ne_zero (pow_ne_zero 2 (h.regular t m))) e
  rw [← v] at dg
  apply (dg.comp _ du).congr_of_eventuallyEq
  filter_upwards [h.image_open.mem_nhds a] with x hx
  rw [Function.comp_apply,← eq _ (Function.invFunOn_mem hx),Function.invFunOn_eq hx]

theorem first {t : ℝ} (m : t ∈ range τ) :
    HasDerivAt (profile P) (-V F.K 0 (1,0) t 0 0) (ratio F t) := by
  have nz := h.regular t m
  apply (h.along (g := (A F 0)⁻¹) m
    (fun r mr => by rw [h.profile_eq mr,one_div]; rfl) ((rate_A F t).inv nz)).congr_deriv
  exact div_mul_cancel₀ _ (pow_ne_zero 2 nz)

theorem second {t : ℝ} (m : t ∈ range τ) :
    HasDerivAt (deriv (profile P)) (F.K t 0 0 * A F 0 t ^ 3) (ratio F t) := by
  have v : HasDerivAt (fun r => V F.K 0 (1,0) r 0 0) (-(F.K t 0 0 * A F 0 t)) t := by
    have d := (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp (deviation F.cont 0 (1,0) t).law 0 0
    simpa [A,Matrix.mul_apply] using d
  apply (h.along (g := fun r => -V F.K 0 (1,0) r 0 0) m
    (fun _ mr => (h.first mr).deriv) v.neg).congr_deriv
  ring

theorem read_coefficient {t : ℝ} (m : t ∈ range τ) :
    coefficient (profile P) (ratio F t) = F.K t 0 0 := by
  rw [coefficient,h.profile_eq m,(h.second m).deriv]
  have nz := h.regular t m
  field_simp

theorem graph : Graph (coordinates P) (profile P) := by
  rw [h.coord_image]
  have s : ContinuousOn (deriv (deriv (profile P))) (ratio F '' range τ) := by
    let u := Function.invFunOn (ratio F) (range τ)
    have c : Continuous (fun t => F.K t 0 0 * A F 0 t ^ 3) :=
      (F.cont.matrix_elem 0 0).mul ((continuous_iff_continuousAt.mpr
        (fun t => (rate_A F t).continuousAt)).pow 3)
    have a : ContinuousOn ((fun t => F.K t 0 0 * A F 0 t ^ 3) ∘ u) (ratio F '' range τ) :=
      fun _ m => (c.continuousAt.comp (h.inverse_cont m)).continuousWithinAt
    apply a.congr
    rintro _ ⟨t,m,rfl⟩
    rw [Function.comp_apply,show u (ratio F t) = t from h.ordered.injOn.leftInvOn_invFunOn m,
      (h.second m).deriv]
  refine ⟨h.image_open,(h.interval.isPreconnected.image _ h.continuous).ordConnected.convex,
    ⟨0,h.launch,ratio_zero F⟩,?_,?_,?_,s,?_,?_⟩
  · rintro _ ⟨_,m,rfl⟩
    rw [h.profile_eq m]
    exact one_div_pos.mpr (h.positive m)
  · rintro _ ⟨_,m,rfl⟩
    exact (h.first m).differentiableAt
  · rintro _ ⟨_,m,rfl⟩
    exact (h.second m).differentiableAt
  · simpa [ratio_zero,A,J,initial F.cont] using h.profile_eq h.launch
  · simpa [ratio_zero,V,initial F.cont] using (h.first h.launch).deriv

theorem compatible : Compatible P := by
  refine ⟨h.graph,?_,fun x => F.K x 0 0,F.cont.matrix_elem 0 0,?_⟩
  · intro e
    have m := mem_range_self (f := τ) e
    rw [h.coordinate,h.profile_eq m,h.data,sample_eq,ratio]
    have nz := h.regular _ m
    congr 1 <;> field_simp
  · rintro _ ⟨e,rfl⟩
    dsimp only
    rw [← duration_eq,h.elapsed,h.coordinate,h.read_coefficient (mem_range_self e)]

end Describes

theorem Compatible.with_law (d : Compatible P)
    (fit : ∀ x ∈ coordinates P, F.K (duration (profile P) x) 0 0 = coefficient (profile P) x) :
    Describes P F (time P) := by
  have h := d.graph
  have eq : range (time P) = duration (profile P) '' coordinates P := by
    rw [show time P = duration (profile P) ∘ (fun e => (P e).coordinate)
      from funext (duration_eq P),range_comp]
    rfl
  have u : ContinuousOn (duration (profile P)) (coordinates P) :=
    fun _ m => (h.rate m).continuousAt.continuousWithinAt
  have p {x : ℝ} (m : x ∈ coordinates P) :=
    h.predict h.domain h.interval h.launch (Subset.refl _) F fit m
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact open_range h.domain h.interval u h.increasing
  · rw [eq]
    exact (h.interval.isPreconnected.image _ u).ordConnected.convex
  · rw [eq]
    exact ⟨0,h.launch,by simp [duration]⟩
  · rw [eq]
    rintro _ ⟨x,m,rfl⟩
    rw [← read_A,p m,A_encode]
    exact (one_div_pos.mpr (h.positive x m)).ne'
  · intro e
    rw [duration_eq,p (show (P e).coordinate ∈ coordinates P from mem_range_self e)]
    exact d.reproduce e

theorem Compatible.realized (d : Compatible P) : ∃ F, Describes P F (time P) := by
  obtain ⟨k,c,fit⟩ := d.extend
  let F : Tidal 1 := ⟨fun t => Matrix.of fun _ _ => k t,continuous_matrix (fun _ _ => c),
    fun _ => rfl⟩
  exact ⟨F,d.with_law fit⟩

/-- A data-only criterion, with unique elapsed time even when the global
continuation of the inferred tidal coefficient is nonunique. -/
theorem clock_iff (P : E → Record) :
    Compatible P ↔ ∃! τ : E → ℝ, ∃ F, Describes P F τ := by
  constructor
  · intro h
    refine ⟨time P,h.realized,?_⟩
    rintro τ ⟨_,d⟩
    exact d.elapsed.symm
  · rintro ⟨_,⟨_,h⟩,_⟩
    exact h.compatible

end
end Theory.JacobiEvolution.Relational
