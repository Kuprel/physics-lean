import CheckUniform
import math.WilsonForms

/-!
# Complete monotonicity on the actual continuum reflection form

Prove reflection positivity for arbitrary finite real combinations
of positive-time words, with the actual Wilson law and sampling
limit. This permits arbitrarily high differences in a displaced
insertion.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

theorem reflect_swap (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (l : ℕ+) (β : ℝ) (u v : C(Configuration g l,ℂ)) :
    WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) u v =
      WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) v u := by
  let f (U : Configuration g l) := star (u (timeMirrorLinks U)) * v U
  have m := reversal_law ν l β
  have b : Continuous f := ((u.continuous.comp (reversal g l).continuous).star).mul v.continuous
  have e := integral_map (μ:=wilsonLaw g l β ν) m.measurable.aemeasurable b.aestronglyMeasurable
  rw [m.map_eq] at e
  have a (U : Configuration g l) :
      f (reversal g l U) = star (star (v (reversal g l U)) * u U) := by
    change star (u (timeMirrorLinks (timeMirrorLinks U))) * v (reversal g l U) = _
    rw [twice_links,star_mul,star_star]
  simp only [a,Complex.star_def,integral_conj] at e
  exact (congrArg Complex.re e).trans (Complex.conj_re _)

theorem box_symmetric (D : WilsonData B C) (p : ℕ → ℕ) (i : ℕ × ℕ)
    (u v : Raw C) : kernelAt D p i u v = kernelAt D p i v u := by
  have := C.probability
  have := C.invariantHaar
  exact reflect_swap C.haar _ _ _ _

abbrev Front (C : WilsonFamily g) := ↥(Future C)

def base (x y : Front C) := kernel E.lattice T x y

def sample (i : ℕ × ℕ) (x y : Front C) := kernelAt E.lattice E.periods i x y

theorem base_symm (x y : Front C) : E.base x y = E.base y x := by
  apply tendsto_nhds_unique (kernel_limit E.lattice E.readings x.property y.property)
  exact (kernel_limit E.lattice E.readings y.property x.property).congr'
    (Eventually.of_forall fun i => box_symmetric _ _ i _ _)


def localEvaluation (i : ℕ × ℕ) (x : Combo (Front C)) :=
  Combo.eval (fun y : Front C => observable E.lattice (symmetric C) i.2 (E.periods i.1) y.val) x

theorem local_front (x : Combo (Front C)) :
    ∀ᶠ i in latticeLimit, ∀ U V, EqOn U V
        (front (C.period (E.periods i.1) * C.denominator i.2) (half C i.2 (E.periods i.1))) →
      E.localEvaluation i x U = E.localEvaluation i x V := by
  induction x with
  | atom y => exact front_eventually E.lattice E.trajectory (symmetric_approx C) E.increasing y.property
  | sub x a y hx hy =>
    filter_upwards [hx,hy] with i h k
    intro U V e
    unfold localEvaluation at *
    simp only [Combo.eval,ContinuousMap.sub_apply,ContinuousMap.smul_apply,h U V e,k U V e]

theorem base_pos (x : Combo (Front C)) : 0 ≤ pair E.base x x := by
  refine ge_of_tendsto (pair_tendsto E.base (B:=E.sample)
    (fun u v => kernel_limit E.lattice E.readings u.property v.property) x x) ?_
  filter_upwards [E.local_front x] with i b
  have := C.probability
  have := C.invariantHaar
  let N := i.2
  let m := E.periods i.1
  let l := C.period m * C.denominator N
  let ν := wilsonLaw g l (C.beta N m) C.haar
  have : IsProbabilityMeasure ν := by
    unfold ν
    rw [law_eq]
    exact WilsonResampling.tilt_prob _ _ (WilsonResampling.density_pos _)
  let R := fun y : Front C => observable E.lattice (symmetric C) N m y.val
  rw [show E.sample i = fun u v => WilsonPairing.reflect ν (reversal g l) (R u) (R v) from rfl,
    pair_eval _ (by intros; rw [WilsonPairing.sub_left,WilsonPairing.scale_left])
      (by intros; rw [WilsonPairing.sub_right,WilsonPairing.scale_right])]
  exact reflection_positive C.haar _ (even_period E.trajectory _ _) (E.localEvaluation i x)
    (fun U V h => b U V (h.mono subset_union_left))



def travel (s : ℝ) (x : Front C) : Front C :=
  ⟨shift (max s 0) x,shift_future x.property (le_max_right _ _)⟩

theorem travel_val {s : ℝ} (hs : 0 ≤ s) (x : Front C) :
    (travel s x).val = shift s x.val := by simp only [travel,max_eq_left hs]

theorem base_move {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Front C) :
    E.base (travel s x) (travel t y) = E.base x (travel (t+s) y) := by
  have e := disjoint_halves E.lattice (shift_future x.property hs) (shift_future y.property ht)
  unfold base kernel
  rw [travel_val hs,travel_val ht,travel_val (add_nonneg ht hs),
    ← stationary_time E.lattice E.readings e s,shift_append,reflect_shift,shift_shift,
    neg_add_cancel,shift_zero,shift_shift]

theorem travel_zero (x : Front C) : travel 0 x = x := by
  ext1
  rw [travel_val le_rfl,shift_zero]

theorem base_swap {s : ℝ} (hs : 0 ≤ s) (x y : Front C) :
    E.base x (travel s y) = E.base y (travel s x) := by
  have p := E.base_move hs le_rfl y x
  rw [travel_zero,zero_add] at p
  exact (E.base_symm _ _).trans p

theorem travel_bound {s : ℝ} (hs : 0 ≤ s) (y : Front C) :
    E.base (travel s y) (travel s y) ≤ E.base y y := by
  have a := path E.lattice E.readings y.property
  have k := a.convex (reflection_form E.lattice E.trajectory E.increasing E.readings)
  have b := k.uniform (trace_continuous E.lattice E.continuum.reconstruction y.property)
    (trace_integer E.lattice E.continuum.phaseCorrelations y.property)
  have d := k.decreasing b (mem_Ici.mpr le_rfl) (mem_Ici.mpr (add_nonneg hs hs)) (add_nonneg hs hs)
  unfold base
  rw [travel_val hs,a.pair _ _ hs hs]
  simpa only [tracePair,shift_zero] using d

def flow : WilsonForms.Flow (Front C) where
  K t x y := E.base x (travel t y)
  move := travel
  symm _ h := E.base_swap h
  add _ _ h k := E.base_move k h
  pos x := by simp only [travel_zero]; exact E.base_pos x
  bounded x y := by
    refine ⟨(E.base x x + E.base y y)/2,?_⟩
    intro t ht
    have a := E.base_pos (sub (atom x) 1 (atom (travel t y)))
    have b := E.base_pos (sub (atom x) (-1) (atom (travel t y)))
    simp only [left,right,atom_pair,E.base_symm (travel t y) x] at a b
    have u := E.travel_bound ht y
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem kernel_zero : E.flow.K 0 = E.base := by
  funext x y
  simp only [flow,travel_zero]

theorem kernel_read {t : ℝ} (ht : 0 ≤ t) (x y : Front C) :
    E.flow.K t x y = (read T none (reflected E.lattice x.val ++ shift t y.val)).re := by
  simp only [flow,base,travel_val ht,kernel]


end EuclideanData

end Reflected


end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.base_symm
#print axioms WilsonPublicCheck.Reflected.EuclideanData.base_pos
#print axioms WilsonPublicCheck.Reflected.EuclideanData.flow
#print axioms WilsonPublicCheck.Reflected.EuclideanData.kernel_read
