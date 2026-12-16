import FromAxioms.RegulatedCuts

/-!
# Detecting geometric boundary area by two independent local samples

At a regular surface point the bulk occupies half of a shrinking ball.
At a measure-theoretic interior or exterior point it occupies all or
none. Twice the probability that two independent samples disagree
therefore converges to the indicator of the surface. The proof uses
only these density conditions, so the local probabilities can also
come from a common family of shrinking coordinate neighborhoods.
-/
namespace FromAxioms.HomologyCuts
open MeasureTheory Set Filter Topology
noncomputable section
variable {V : Type*} [MeasurableSpace V]

def inside (x : V → Bool) := {p | x p = true}

theorem pair_probability (μ : Measure V) [IsProbabilityMeasure μ]
    (x : V → Bool) (hx : Measurable x) :
    perimeter (μ.prod μ) x = 2 * μ.real (inside x) * (1 - μ.real (inside x)) := by
  let s := inside x
  have hs : MeasurableSet s := hx (measurableSet_singleton true)
  have e : (fun p : V × V => (diff (x p.1) (x p.2) : ℝ)) =
      ((s ×ˢ sᶜ) ∪ (sᶜ ×ˢ s)).indicator 1 := by
    funext p
    cases h : x p.1 <;> cases k : x p.2 <;> simp [s,inside,h,k,diff,Set.indicator]
  have dis : Disjoint (s ×ˢ sᶜ) (sᶜ ×ˢ s) :=
    Set.disjoint_left.mpr fun _ ha hb => hb.1 ha.1
  have he (a b : Set V) : (μ.prod μ).real (a ×ˢ b) = μ.real a * μ.real b := by
    simp only [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rw [perimeter,e,integral_indicator_one ((hs.prod hs.compl).union (hs.compl.prod hs)),
    measureReal_union dis (hs.compl.prod hs),he,he,measureReal_compl hs,probReal_univ]
  unfold s
  ring

def RegularAt (μ : ℕ → Measure V) (x : V → Bool) (surface : Set V) (p : V) : Prop :=
  ∃ d : ℝ, Tendsto (fun n => (μ n).real (inside x)) atTop (𝓝 d) ∧
    (d = 0 ∨ d = 1/2 ∨ d = 1) ∧ (p ∈ surface ↔ d = 1/2)

theorem surface_limit (μ : ℕ → Measure V) [∀ n, IsProbabilityMeasure (μ n)]
    {x : V → Bool} (hx : Measurable x) {surface : Set V} {p : V}
    (h : RegularAt μ x surface p) :
    Tendsto (fun n => perimeter ((μ n).prod (μ n)) x) atTop
      (𝓝 (surface.indicator (1 : V → ℝ) p / 2)) := by
  obtain ⟨d,hd,values,hs⟩ := h
  have eq : surface.indicator (1 : V → ℝ) p / 2 = 2*d*(1-d) := by
    rcases values with rfl|rfl|rfl <;> norm_num [Set.indicator,hs]
  simp only [pair_probability _ x hx,eq]
  exact (hd.const_mul 2).mul (tendsto_const_nhds.sub hd)

/-- The same nonnegative interface weights work simultaneously for every
Boolean regrouping, even at a point shared by several minimizing cuts. -/
theorem surface_interfaces (μ : ℕ → Measure V) [∀ n, IsProbabilityMeasure (μ n)]
    (c : V → Bits) (hc : Measurable c) (surface : (V → Bool) → Set V) (p : V)
    (h : ∀ f : Bits → Bool, RegularAt μ (f ∘ c) (surface (f ∘ c)) p) :
    ∃ w : Bits → Bits → ℝ, (∀ i j, 0 ≤ w i j) ∧ ∀ f,
      (surface (f ∘ c)).indicator (1 : V → ℝ) p / 2 = cost w f :=
  interfaces_of_limit (fun n => (μ n).prod (μ n)) c hc _
    (fun f => surface_limit μ ((measurable_of_finite f).comp hc) (h f))
end
end FromAxioms.HomologyCuts
