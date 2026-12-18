import CheckDoubling

/-!
# Spatially displaced Wilson increments at double distance

The detector may be displaced by an arbitrary spatial lattice
translation chosen after seeing the cutoff and the volume. Slide
half the time displacement onto the detector before applying
reflection positivity.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace Spatial
variable {g : GaugeGroup} {l : ℕ+}

abbrev Offset (l : ℕ+) := {z : Site l // z timeAxis = 0}

theorem shifted_comm (U : Configuration g l) (a b : Site l) :
    shifted g a (shifted g b U) = shifted g b (shifted g a U) := by
  funext j
  change U (j.1+a+b,j.2) = U (j.1+b+a,j.2)
  rw [add_right_comm]

theorem commute (U : Configuration g l) (z : Offset l) :
    shifted g z.val (timeMirrorLinks U) = timeMirrorLinks (shifted g z.val U) := by
  have a (x : Site l) : timeMirror (x+z.val) = timeMirror x + z.val := by
    funext i
    by_cases e : i = timeAxis
    · subst i
      simp [timeMirror,z.property]
    simp [timeMirror,e]
  have b (x : Site l) (i : Axis) :
      timeMirror x + z.val - Pi.single i 1 = timeMirror x - Pi.single i 1 + z.val := by abel
  funext j
  simp only [timeMirrorLinks,shifted,ContinuousMap.coe_mk,slide,Equiv.coe_fn_mk,a,b]

theorem inside {T : ℕ} (z : Offset l) {e : Link l} (h : e ∈ front l T) :
    slide z.val e ∈ front l T := by
  simp only [front,mem_ofPred_eq,height,slide,Equiv.coe_fn_mk,Pi.add_apply,
    z.property,add_zero] at h ⊢
  exact h

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

def innerAt (f h : C(Configuration g l,ℂ)) :=
  WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) f h

theorem translated_norm (z : Offset l) (f : C(Configuration g l,ℂ)) :
    innerAt ν β (f.comp (shifted g z.val)) (f.comp (shifted g z.val)) =
      innerAt ν β f f := by
  let H (U : Configuration g l) := star (f (timeMirrorLinks U)) * f U
  have c : Continuous H :=
    ((f.continuous.comp (reversal g l).continuous).star).mul f.continuous
  have m := shift_law ν z.val β
  have e := integral_map (μ := wilsonLaw g l β ν)
    m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at e
  unfold innerAt WilsonPairing.reflect
  change (∫ U, star (f (shifted g z.val (timeMirrorLinks U))) * f (shifted g z.val U)
    ∂wilsonLaw g l β ν).re = _
  simp only [commute]
  exact congrArg Complex.re e.symm

theorem spatial_bound {T : ℕ} (e : l.val = 2*T) (z : Offset l)
    (f : C(Configuration g l,ℂ))
    (v : ∀ U V, EqOn U V (front l T) → f U = f V) :
    |innerAt ν β f (f.comp (shifted g z.val))| ≤ innerAt ν β f f := by
  let h := f.comp (shifted g z.val)
  have b : ∀ U V, EqOn U V (front l T) → h U = h V :=
    fun U V d => v _ _ (fun _ j => d (inside z j))
  have a (r : ℝ) : 0 ≤ innerAt ν β (f-r • h) (f-r • h) := by
    apply reflection_positive ν β e
    intro U V j
    have x := j.mono subset_union_left
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,v U V x,b U V x]
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]
    exact WilsonResampling.tilt_prob _ _ (WilsonResampling.density_pos _)
  have d (r : ℝ) : 0 ≤ innerAt ν β f f - 2*r*innerAt ν β f h + r^2*innerAt ν β f f := by
    have t : innerAt ν β h h = innerAt ν β f f := translated_norm ν β z f
    have u := a r
    unfold innerAt at u t ⊢
    rw [WilsonPairing.sub_left,WilsonPairing.sub_right,WilsonPairing.scale_left,
      WilsonPairing.sub_right,WilsonPairing.scale_right,WilsonPairing.scale_right,t,
      reflect_swap ν l β h f] at u
    linarith only [u]
  change |innerAt ν β f h| ≤ _
  exact abs_le.mpr ⟨by linarith only [d (-1)],by linarith only [d 1]⟩

variable {C : WilsonFamily g} {B : Maxwell.Reference g} (D : WilsonData B C)
  {w : Raw C} (hw : w ∈ Future C) (N m k : ℕ)

theorem transfer (f h : C(Configuration g (C.period m * C.denominator N),ℂ)) :
    innerAt ν β (f.comp (shifted g (delta C N m k))) h =
      innerAt ν β f (h.comp (shifted g (delta C N m k))) := by
  let l := C.period m * C.denominator N
  let j := shifted g (delta C N m k)
  let F (U : Configuration g l) := star (f (j (timeMirrorLinks U))) * h U
  have c : Continuous F :=
    (((f.continuous.comp j.continuous).comp (reversal g l).continuous).star).mul h.continuous
  have q := shift_law ν (delta C N m k) β
  have e := integral_map (μ := wilsonLaw g l β ν)
    q.measurable.aemeasurable c.aestronglyMeasurable
  rw [q.map_eq] at e
  simp only [F,j,slide_reverse] at e
  exact congrArg Complex.re e

def displacedPair (z : Offset (C.period m * C.denominator N)) (w : Raw C) (i j : ℕ) :=
  innerAt C.haar (C.beta N m) (insertionDelta D N m k i w)
    ((insertionDelta D N m k j w).comp (shifted g z.val))

include hw in
theorem move (z : Offset (C.period m * C.denominator N)) (i j r : ℕ) :
    displacedPair D N m k z w (i+r) j = displacedPair D N m k z w i (j+r) := by
  have := C.probability
  have := C.invariantHaar
  unfold displacedPair
  rw [delta_add D N m k i r hw,transfer C.haar (C.beta N m) N m (k*r),
    delta_add D N m k j r hw]
  congr 1
  ext U : 1
  simp only [ContinuousMap.comp_apply,shifted_comm U (delta C N m (k*r))]

variable (p : ℕ → ℕ) (b : ℕ × ℕ) (c : WilsonTrajectory B C)

include hw c in
theorem increment_norm (i : ℕ) (a : Visible C w k (p b.1) b.2)
    (h : i ≤ horizon C k (p b.1)) :
    let f := insertionDelta D b.2 (p b.1) k i w
    innerAt C.haar (C.beta b.2 (p b.1)) f f = measured D p k w b i := by
  let l := C.period (p b.1) * C.denominator b.2
  have := C.probability
  have := C.invariantHaar
  have : IsProbabilityMeasure (wilsonLaw g l (C.beta b.2 (p b.1)) C.haar) := by
    rw [law_eq]
    exact WilsonResampling.tilt_prob _ _ (WilsonResampling.density_pos _)
  intro f
  rw [← orbit_pair D c p k hw b i (front_visible a i (by omega))
    (front_visible a (i+1) (by omega))]
  unfold innerAt f insertionDelta
  rw [WilsonPairing.sub_left,WilsonPairing.sub_right,WilsonPairing.sub_right]
  rfl

include hw c in
theorem middle (z : Offset (C.period (p b.1) * C.denominator b.2)) (n : ℕ)
    (a : Visible C w k (p b.1) b.2) (h : n ≤ horizon C k (p b.1)) :
    |displacedPair D b.2 (p b.1) k z w (2*n) 0| ≤ measured D p k w b n := by
  have := C.probability
  have := C.invariantHaar
  rw [two_mul,move D hw _ _ _ z n 0 n,zero_add,
    ← increment_norm D hw k p b c n a h]
  apply spatial_bound C.haar _ (even_period c b.2 (p b.1))
  intro U V t
  exact congrArg₂ (· - ·) (front_visible a (n+1) (by omega) U V t)
    (front_visible a n (by omega) U V t)

theorem zero_translate (f : C(Configuration g l,ℂ)) : f.comp (shifted g 0) = f := by
  apply ContinuousMap.ext
  intro U
  apply congrArg f
  funext e
  change U (e.1+0,e.2) = _
  rw [add_zero]

include hw c in
theorem middle_zero (n : ℕ) (a : Visible C w k (p b.1) b.2)
    (h : n ≤ horizon C k (p b.1)) :
    displacedPair D b.2 (p b.1) k ⟨0,rfl⟩ w (2*n) 0 = measured D p k w b n := by
  rw [two_mul,move D hw _ _ _ _ n 0 n,zero_add,displacedPair,zero_translate]
  exact increment_norm D hw k p b c n a h

end Spatial

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

abbrev Plane (b : ℕ × ℕ) := Spatial.Offset
  (M.run.family.period (M.data.periods b.1) * M.run.family.denominator b.2)

def response (b : ℕ × ℕ) (n : ℕ) (z : M.Plane b) :=
  Spatial.displacedPair M.data.lattice b.2 (M.data.periods b.1) 1 z M.probe (2*n) 0

theorem response_max :
    ∀ᶠ b in latticeLimit, ∀ n, n ≤ M.room b →
      M.response b n ⟨0,rfl⟩ = M.reading b n ∧
        ∀ z, |M.response b n z| ≤ M.reading b n := by
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future] with b a
  intro n e
  exact ⟨Spatial.middle_zero M.data.lattice M.probe_future 1 M.data.periods b
    M.data.trajectory n a e,fun z =>
    Spatial.middle M.data.lattice M.probe_future 1 M.data.periods b M.data.trajectory z n a e⟩

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Spatial.middle
#print axioms WilsonPublicCheck.MatchedModel.response_max
