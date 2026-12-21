import checks.CheckLoopCrossing
import math.LoopPair

/-!
# Link reflection positivity for the glued Wilson measure

The exponent is a sum of a function of each half and a nonnegative
multiple of a sum of character kernels. Its exponential is therefore
positive on every continuous real half-lattice observable.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WilsonTransfer Real
attribute [local instance] Mirror.periodic_prob
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ} (U V : Configuration g l)
  (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ)

abbrev pairs (l : ℕ+) (ν : Measure g.image) :=
  (productLaw l ν).prod (productLaw l ν)

def normalizer (l : ℕ+) (ν : Measure g.image) (β : ℝ) :=
  ∫ X, density (action g l β) X ∂productLaw l ν

theorem normalizer_pos (l : ℕ+) : 0 < normalizer l ν β :=
  partition_pos _ _ (density_pos _)

def weightPair (l : ℕ+) (T : ℕ) (ν : Measure g.image) (β : ℝ) :
    C(Configuration g l × Configuration g l,ℝ) :=
  ⟨fun p => density (action g l β) (paste T p.1 p.2) / normalizer l ν β,
    ((density _).continuous.comp (paste_cont g l T)).div_const _⟩

def halfWeight (T : ℕ) (β : ℝ) (U : Configuration g l) := exp (-β * gluePrice T U U / 2)

theorem half_cont (g : GaugeGroup) (l : ℕ+) (T : ℕ) :
    Continuous (halfWeight (g:=g) (l:=l) T β) := by
  have a : Continuous (fun U : Configuration g l => (U,U)) := continuous_id.prodMk continuous_id
  have c : Continuous (fun U : Configuration g l => gluePrice T U U) := by
    unfold gluePrice
    apply Continuous.add
    · exact (energy_cont g l).comp ((paste_cont g l T).comp a)
    simp only [coupling,mul_inv_cancel,(colour g).identity]
    exact continuous_const
  exact (((continuous_const (y := -β)).mul c).div_const 2).rexp

theorem joined (h : l.val = 2*T) :
    density (action g l β) (paste T U V) = halfWeight T β U * halfWeight T β V *
      exp (β * ∑ p : Face l, coupling T p U V) := by
  rw [weight,halfWeight,halfWeight,← exp_add,← exp_add]
  have d := glue_double U V h
  rw [gluePrice] at d
  apply congrArg exp
  linarith only [congrArg (β * ·) d]

theorem pair_positive (h : l.val = 2*T) (q : 0 ≤ β) {f : Configuration g l → ℝ} (c : Continuous f) :
    0 ≤ ∫ p, weightPair l T ν β p * (f p.1 * f p.2) ∂pairs l ν := by
  have b := ((square_total g l T).scale q).exponential (productLaw l ν)
    ((half_cont β g l T).mul c)
  apply (div_nonneg b (normalizer_pos ν β l).le).trans_eq
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [weightPair,ContinuousMap.coe_mk,joined _ _ _ h,Pi.mul_apply]
  ring

variable [ν.IsHaarMeasure]

theorem pair_mean (h : l.val = 2*T) (t : 2 ≤ T)
    {F : Configuration g l → ℝ} (c : Continuous F) (f : ∀ X k, F (turn k X) = F X) :
    (∫ p, weightPair l T ν β p * F (paste T p.1 p.2) ∂pairs l ν) =
      ∫ X, F X ∂wilsonLaw g l β ν := by
  let D := density (action g l β)
  let A : C(Configuration g l,ℝ) := ⟨F,c⟩
  have w := paste_prior h t ν (D.continuous.mul c)
    (by
      intro X k
      simp only [Pi.mul_apply,D,weight,energy_turn,f])
  simp only [Pi.mul_apply] at w
  change _ = ∫ X, A X ∂wilsonLaw g l β ν
  rw [law_eq,integral_tilt _ _ (density_pos _)]
  change _ = (∫ X, D X*F X ∂productLaw l ν) / normalizer l ν β
  rw [← w]
  simp only [weightPair,ContinuousMap.coe_mk,D,div_mul_eq_mul_div,integral_div,pairs]

theorem pair_read (h : l.val = 2*T) (t : 2 ≤ T)
    {i : Axis} (q : i ≠ timeAxis) {n m : ℕ} (a : n < T) (b : m < T) (r : ℕ) :
    (∫ p, weightPair l T ν β p * (colour g).trace (archMap g l i r n p.1 *
        (archMap g l i r m p.2)⁻¹) ∂pairs l ν) =
      W ν β l i r (m+(1+n)) := by
  let x := -unitStep l timeAxis - disp l timeAxis m
  rw [← at_origin x i r _ ν β,← pair_mean ν β h t (rectangle_cont _ _ _ _ _)
    (fun Y k => rectangle_turn Y _ _ _ _ _ k)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have d : edge T (-unitStep l timeAxis + disp l i r) := by
    have e : height (-unitStep l timeAxis + disp l i r) = height (-unitStep l timeAxis) :=
      space_height q _ _
    unfold edge
    rw [e]
    exact edge_zero h
  dsimp only [x,archMap,ContinuousMap.coe_mk]
  rw [← link_stitch _ _ _ _ q (paste_cut _ _ (edge_zero h)) (paste_cut _ _ d),paste_flip _ _ h,
    paste_arch _ _ h q a,paste_arch _ _ h q b]

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.pairs
#print axioms WilsonPublicCheck.Creutz.normalizer
#print axioms WilsonPublicCheck.Creutz.normalizer_pos
#print axioms WilsonPublicCheck.Creutz.weightPair
#print axioms WilsonPublicCheck.Creutz.halfWeight
#print axioms WilsonPublicCheck.Creutz.half_cont
#print axioms WilsonPublicCheck.Creutz.joined
#print axioms WilsonPublicCheck.Creutz.pair_positive
#print axioms WilsonPublicCheck.Creutz.pair_mean
#print axioms WilsonPublicCheck.Creutz.pair_read
