import FromAxioms.YorkMomentum

/-!
# Variation of the regulated action at a timelike cutoff

The radial integral is per tangential coordinate area, after tangential
integration by parts with no corner variation. Use Gaussian distance
r ∈ [a,b] increasing outwards. The inner metric is held fixed. We keep
the two endpoint terms of the bulk action explicitly before adding the
Gibbons–Hawking–York term. The counterterm lives at the outer end only.
-/

namespace FromAxioms.RegulatedAction
noncomputable section
open CutoffForm YorkMomentum Filter Topology Set MeasureTheory
open scoped Real

/-- The intrinsic term contains no radial derivatives. The first
argument of every field is the variation parameter. -/
structure Family where
  h : ℝ → ℝ → Form
  K : ℝ → ℝ → Form
  I : ℝ → ℝ → ℝ

variable (a b G L : ℝ) (F : Family)

def radial (x r : ℝ) := bulk (F.I x r) (F.h x r) (F.K x r)
def surface (x r : ℝ) := 2 * vol (F.h x r) * tr (F.h x r) (F.K x r)

def regulated (x : ℝ) :=
  ((∫ r in a..b, radial F x r) + counter L (F.h x b)) / (16*π*G)

/-- The local curvature split supplies `identity` before integration.
The outward normals of the two ends have opposite signs. -/
theorem add_surface (x : ℝ) (R dS : ℝ → ℝ)
    (identity : ∀ r ∈ uIcc a b, R r + dS r = radial F x r)
    (hd : ∀ r ∈ uIcc a b, HasDerivAt (surface F x) (dS r) r)
    (hr : IntervalIntegrable R volume a b) (hi : IntervalIntegrable dS volume a b) :
    ((∫ r in a..b, R r) + (surface F x b - surface F x a) + counter L (F.h x b)) /
      (16*π*G) = regulated a b G L F x := by
  rw [regulated,← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    ← intervalIntegral.integral_add hr hi,intervalIntegral.integral_congr identity]

/-- A standard dominated variation hypothesis for the one-dimensional
integral, without prescribing the derivative at the cutoff. -/
def Regular : Prop :=
  ∃ (d : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (s : Set ℝ), s ∈ 𝓝 (0:ℝ) ∧
    (∀ᶠ x in 𝓝 (0:ℝ), AEStronglyMeasurable (radial F x) (volume.restrict (uIoc a b))) ∧
    IntervalIntegrable (radial F 0) volume a b ∧
    AEStronglyMeasurable (d 0) (volume.restrict (uIoc a b)) ∧
    (∀ r ∈ uIcc a b, ∀ x ∈ s, ‖d x r‖ ≤ B r) ∧
    IntervalIntegrable B volume a b ∧
    ∀ r ∈ uIcc a b, ∀ x ∈ s, HasDerivAt (fun y => radial F y r) (d x r) x

/-- E is the variational derivative of the intrinsic term in the
determinant pairing. The radial Euler equation is Π' = ∂L/∂h. -/
structure Variation (H V E : ℝ → Form) : Prop where
  timelike : ∀ r ∈ uIcc a b, det (F.h 0 r) < 0
  normal : ∀ r ∈ uIcc a b, HasDerivAt (F.h 0) (F.K 0 r + F.K 0 r) r
  metric : ∀ r ∈ uIcc a b, HasDerivAt (fun x => F.h x r) (H r) 0
  curvature : ∀ r ∈ uIcc a b, HasDerivAt (fun x => F.K x r) ((1/2:ℝ) • V r) 0
  intrinsic : ∀ r ∈ uIcc a b, HasDerivAt (fun x => F.I x r) (co (E r) (H r)) 0
  derivative : ∀ r ∈ uIcc a b, HasDerivAt H (V r) r
  fixed : H a = 0
  euler : ∀ r ∈ uIcc a b, HasDerivAt (fun t => momentum (F.h 0 t) (F.K 0 t))
    (force (E r) (F.h 0 r) (F.K 0 r)) r

variable {a b F} {H V E : ℝ → Form}

theorem on_shell (hr : Regular a b F) (hv : Variation a b F H V E) :
    HasDerivAt (fun x => ∫ r in a..b, radial F x r)
      (co (momentum (F.h 0 b) (F.K 0 b)) (H b)) 0 := by
  obtain ⟨d,B,s,hs,hm,hi,hd,hb,hB,h⟩ := hr
  obtain ⟨hint,hder⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := radial F) (F' := d) hs hm hi hd
    (Eventually.of_forall fun r h' => hb r (uIoc_subset_uIcc h')) hB
    (Eventually.of_forall fun r h' => h r (uIoc_subset_uIcc h'))
  have eq (r : ℝ) (ht : r ∈ uIcc a b) :
      HasDerivAt (fun t => co (momentum (F.h 0 t) (F.K 0 t)) (H t)) (d 0 r) r := by
    have e := variation (h := fun x => F.h x r) (x := 0) (E r) (hv.timelike r ht) (hv.metric r ht) (hv.curvature r ht)
      (hv.intrinsic r ht)
    exact (co_deriv (hv.euler r ht) (hv.derivative r ht)).congr_deriv
      (e.unique (h r ht 0 (mem_of_mem_nhds hs)))
  refine hder.congr_deriv ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt eq hint,hv.fixed]
  simp [co]

/-- Brown–York stress as the metric derivative of the regulated action. -/
theorem brown_york (hr : Regular a b F) (hv : Variation a b F H V E) :
    HasDerivAt (regulated a b G L F)
      (vol (F.h 0 b) / 2 * pairing (F.h 0 b) (stress G L (F.h 0 b) (F.K 0 b)) (H b)) 0 := by
  have h := hv.timelike b right_mem_uIcc
  have hc := counter_variation (h := fun x => F.h x b) (x := 0) L h (hv.metric b right_mem_uIcc)
  exact (((on_shell hr hv).add hc).div_const (16*π*G)).congr_deriv (boundary h _ _ _ _)

end
end FromAxioms.RegulatedAction
