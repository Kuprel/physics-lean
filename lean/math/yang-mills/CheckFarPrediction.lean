import CheckPrediction
import CheckLoss

/-!
# A two-plane approximation test for the far wall

The additional signal supplied by the far wall, given the near one,
is a variance loss on the displaced half. Translate the displacement
out of the loss and into the observable. A fit to that observable on
the original two planes can then be tested on a wider strip.

For each fixed insertion distance one can first take the lattice limit.
The available four-copy bound may depend on this distance. The product
of the two square budgets has to grow subquadratically in the physical
period, with no restriction on the number of terms in a fit.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace Mirror
variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

/-- Compare the original half with a translated half in the same coordinates. -/
theorem shifted_loss (A : Set (Link l)) (z : Site l) (f : C(Configuration g l,ℂ)) :
    let μ := productLaw l ν
    let D := density (action g l β)
    let R := wallLoss μ D (density_pos _)
    let B := slide z ⁻¹' A
    R B (A ∪ B) f = R A (A ∪ slide z '' A) (f.comp (shifted g z)) := by
  let μ := productLaw l ν
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  have w := wall_change μ _ (density_pos (action g l β)) (slide z) (shifted g z)
    (fun _ _ => rfl) (rearrange_haar ν (slide z)) (weight_shifted β z)
  dsimp only
  rw [wallLoss_eq _ _ _ subset_union_right,wallLoss_eq _ _ _ subset_union_left,
    w,w,preimage_union,Set.preimage_image_eq _ (slide z).injective,union_comm]

/-- Only the first fit is required. The shifted fit serves as a competitor. -/
def PlaneFit (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ) (L n : ℕ)
    (f : C(Configuration g l,ℂ)) (ε : ℝ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → C(Configuration g l,ℂ)) (A B : ℝ),
    (∀ i, InSlab 0 (a i)) ∧ (∀ i, InSlab 0 (b i)) ∧
    (∀ U, ∑ i, ‖a i U‖^2 ≤ A) ∧ (∀ U, ∑ i, ‖b i U‖^2 ≤ B) ∧
    A*B/(n+1:ℝ)^2 ≤ ε ∧
    fitError (productLaw l ν) (density_pos (action g l β)) (front l (2*L)) f
      (twoPlanes (2*L) a b) ≤ ε

theorem moveCost_mono {q ε V K : ℝ} (hq : 0 ≤ q) (h : q ≤ ε) (v : V ≤ K) :
    moveCost q V ≤ moveCost ε K := by
  unfold moveCost
  have := hq.trans h
  gcongr

theorem shifted_loss_le (h : l.val = 4*L) {d n : ℕ} (p : d*(n+2) ≤ L)
    (f : C(Configuration g l,ℂ)) {K ε : ℝ}
    (w : InSlab L (later d f)) (k : copies ν L β (later d f) ≤ K)
    (a : PlaneFit ν β L n (later d f) ε) :
    let μ := productLaw l ν
    let D := density (action g l β)
    let A := front l (2*L)
    let B := slide (jump l d) ⁻¹' A
    wallLoss μ D (density_pos _) B (A ∪ B) f ≤ ε + moveCost ε K := by
  obtain ⟨m,a,b,A,B,u,v,r,t,q,e⟩ := a
  have ha : 0 ≤ A := le_trans (by positivity) (r 1)
  have hb : 0 ≤ B := le_trans (by positivity) (t 1)
  have pos := quarter_pos h
  have small : 2*d ≤ L := by rw [Nat.mul_add,Nat.mul_comm d 2] at p; omega
  dsimp only
  rw [shifted_loss ν β]
  exact (prediction_loss ν β h p subset_union_left (slide_front (by omega) (by omega))
    w u v r t).trans (add_le_add e (moveCost_mono (by positivity) q k))

end Mirror

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

/-- Fit the translated increment. The rank, factors, and square budgets
may depend on both lattice indices and on the tolerance. -/
def FitsFar (b : ℕ × ℕ) (i : ℕ) (ε : ℝ) : Prop := by
  let C := M.run.family
  let N := b.2
  let m := M.data.periods b.1
  have := C.probability
  exact PlaneFit C.haar (C.beta N m) (extent C N m) (quarter C m - 2)
    (increment M.data.lattice N m 1 (orbit M.probe 1 (i+1))) ε

theorem far_le_fit (b : ℕ × ℕ) (i : ℕ) {K ε : ℝ}
    (size : 2 ≤ quarter M.run.family (M.data.periods b.1))
    (s : GoodSlab M.run.family b.2 (M.data.periods b.1)
      (increment M.data.lattice b.2 (M.data.periods b.1) 1 (orbit M.probe 1 (i+1))) K)
    (a : M.FitsFar b i ε) : M.far b i ≤ ε + moveCost ε K := by
  let C := M.run.family
  let N := b.2
  let m := M.data.periods b.1
  let L := extent C N m
  let y := insertionDelta M.data.lattice N m 1 i M.probe
  have := C.probability
  have := C.invariantHaar
  have h := extent_eq M.data.trajectory N m
  have j : half C N m = 2*L := by
    change (C.period m * C.denominator N).val / 2 = 2*extent C N m
    unfold C
    rw [h]; omega
  have d : later (blocks C N 1) y =
      increment M.data.lattice N m 1 (orbit M.probe 1 (i+1)) := by
    have z := delta_add M.data.lattice N m 1 i 1 M.probe_future
    rw [mul_one,delta_jump] at z
    refine z.symm.trans ?_
    unfold insertionDelta increment
    rw [orbit_add M.probe 1 (i+1) 1,mul_one]
  have q : blocks C N 1 * (quarter C m - 2 + 2) ≤ L := by
    change 2 ≤ quarter C m at size
    rw [Nat.sub_add_cancel size]
    unfold L extent blocks
    rw [mul_one]
  have w := shifted_loss_le C.haar (C.beta N m) h q y (K := K) (ε := ε)
  rw [d] at w
  have z := w s.1 s.2.2 a
  unfold far displaced
  dsimp only
  rw [delta_jump,j]
  exact z

/-- The approximation requirement concerns each late distance separately.
In particular, it asks for no uniform bound on the fourth moments. -/
def SubquadraticFits : Prop :=
  ∀ᶠ i : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ b in latticeLimit, M.FitsFar b i ε

theorem far_vanishes (i : ℕ) (a : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in latticeLimit, M.FitsFar b i ε) :
    Tendsto (fun b => M.far b i) latticeLimit (𝓝 0) := by
  obtain ⟨K,_,s⟩ := inc_bounded M.data.lattice M.data.trajectory M.data.increasing
    M.data.readings 1 (orbit_good M.probe_future 1 (i+1))
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun b => hx.trans_le (M.far_bounds b i).1
  intro x hx
  have c : Continuous (fun ε => ε + moveCost ε K) := by unfold moveCost; fun_prop
  have u : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,p,e⟩ := (u.and (c.continuousWithinAt.eventually
    (gt_mem_nhds (show 0 + moveCost 0 K < x by simpa [moveCost] using hx)))).exists
  filter_upwards [s,a ε p,(quarter_large M.run.family M.data.increasing).eventually
    (eventually_ge_atTop 2)] with b w v k
  exact (M.far_le_fit b i k w v).trans_lt e

theorem far_fraction_zero (a : M.SubquadraticFits) :
    Tendsto M.farPart lateBoxes (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [M.signal_pos] with y u
    exact hx.trans_le (div_nonneg (M.far_bounds _ _).1 u.le)
  intro x hx
  apply eventually_curry_iff.mpr
  filter_upwards [a] with i h
  filter_upwards [(M.far_vanishes i h).eventually_lt ((M.reading_limit i).const_mul x)
    (mul_pos hx (M.second_pos _)),(M.reading_limit i).eventually
      (lt_mem_nhds (M.second_pos _))] with b v p
  exact (div_lt_iff₀ p).mpr v

theorem near_fraction_limit (a : M.SubquadraticFits) :
    Tendsto M.nearPart lateBoxes (𝓝 (1-Real.exp (-2*M.energyRate))) := by
  simpa only [sub_add_cancel,add_zero] using M.normalized_loss.add (M.far_fraction_zero a)

/-- Under the fit hypothesis, loss at the near wall alone recovers the
sharp exponential decay rate. Only a cofinal lower bound is needed. -/
theorem rate_of_near_fits (a : M.SubquadraticFits) {α : ℝ}
    (h : ∃ᶠ x in lateBoxes, 1 - Real.exp (-2*α) ≤ M.nearPart x) :
    α ≤ M.energyRate := by
  have w := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (M.near_fraction_limit a) h
  have v : Real.exp (-2*M.energyRate) ≤ Real.exp (-2*α) := by linarith
  linarith only [Real.exp_le_exp.mp v]

theorem gap_of_near_fits (a : M.SubquadraticFits)
    {δ : ℝ} (p : 0 < δ) (h : ∃ᶠ x in lateBoxes, δ ≤ M.nearPart x) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have w := p.trans_le (le_of_tendsto_of_tendsto_of_frequently
    tendsto_const_nhds (M.near_fraction_limit a) h)
  have y := Real.exp_lt_one_iff.mp (sub_pos.mp w)
  have z : 0 < M.energyRate := by linarith
  exact ⟨_,by positivity,M.gap_of_energyRate z⟩

/-- A persistent near loss without a gap forces poor fits at a fixed
tolerance along arbitrarily large boxes, at arbitrarily late distances. -/
theorem fit_obstruction (g : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {δ : ℝ} (p : 0 < δ) (h : ∃ᶠ x in lateBoxes, δ ≤ M.nearPart x) :
    ∃ᶠ i in atTop, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ b in latticeLimit, ¬M.FitsFar b i ε := by
  by_contra z
  apply g
  apply M.gap_of_near_fits _ p h
  filter_upwards [not_frequently.mp z] with i t ε e
  exact (not_frequently.mp (fun k => t ⟨ε,e,k⟩)).mono fun _ h => not_not.mp h

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Mirror.shifted_loss_le
#print axioms WilsonPublicCheck.MatchedModel.far_le_fit
#print axioms WilsonPublicCheck.MatchedModel.far_vanishes
#print axioms WilsonPublicCheck.MatchedModel.far_fraction_zero
#print axioms WilsonPublicCheck.MatchedModel.near_fraction_limit
#print axioms WilsonPublicCheck.MatchedModel.gap_of_near_fits
#print axioms WilsonPublicCheck.MatchedModel.fit_obstruction
