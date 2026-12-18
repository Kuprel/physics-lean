import CheckBlocking
import math.WilsonMixture

/-!
# A lower variance bound on extensive sums in each blocked law

For a sum of readings on disjoint patches, subtract any prediction
based on the exterior. Independent noise in the last block step leaves
a fixed fraction of the sum of the individual Haar variances. There
is no factor depending on the number of patches.

For overlapping terms, the final estimate compares a whole block
update to single-link updates. The degree counts the active links
in a single term.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonResampling
namespace Blocking
open YM YM.RG YM.Lattice YM.Wilson Real
open scoped Classical

variable {G : Gauge} {c f : Side} (T : StepData c f)
attribute [local instance] prior_left prior_right

variable {β : ℝ} {k : ℕ}

/-- Conditional density of the coarse lattice given the prediction. -/
def noiseLaw (β : ℝ) (Q : Config G c) : C(Config G c,ℝ) :=
  ⟨T.noise β Q, by
    let u := fun V : Config G c => (Q,V)
    have hu : Continuous u := continuous_const.prodMk continuous_id
    have b := (T.noise_cont (G:=G) β).comp hu
    exact b⟩

theorem noise_positive (β : ℝ) (Q V : Config G c) : 0 < noiseLaw T β Q V := by
  apply Finset.prod_pos
  intro i _
  exact mul_pos (inv_pos.mpr (T.penaltyZ_pos _)) (exp_pos _)

theorem noise_product (β : ℝ) (Q : Config G c) (s : Set (Bond c)) :
    LocalRatio (noiseLaw T β Q) s s :=
  product_ratio (noise_positive T β Q)
    (fun i x => (T.penaltyZ β G)⁻¹ * T.penaltyWeight β (x * (Q i)⁻¹)) (fun _ => rfl) s

theorem noise_cost (a : 0 ≤ β) (Q : Config G c) (s : Finset (Bond c)) (u : s.card ≤ k) :
    LocalCost (noiseLaw T β Q) s (k * (2*β*T.kernel.penalty)) := by
  intro V W e
  have b := T.kernel.penalty_pos
  exact (noise_change T a Q V W s e).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr u) (by positivity))) (noise_positive T β Q W).le)

private theorem prob_finite {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] : SFinite ν := inferInstance

theorem transfer_test (h : T.IsKernel β G) {F : Config G f → ℝ}
    (i : Integrable F (YM.Wilson.prior G f)) (z : ∀ x, 0 ≤ F x)
    {E : C(Config G c,ℝ)} (e : ∀ V, E V = T.push β F V)
    {r : C(Config G c,ℝ)}
    (b : ∀ Q : Config G c, 0 ≤ ∫ x, noiseLaw T β Q x * r x ∂YM.Wilson.prior G c) :
    0 ≤ ∫ x, E x * r x ∂YM.Wilson.prior G c := by
  simp_rw [e,StepData.push]
  have := prob_finite (YM.Wilson.prior G f)
  apply mixture_test (YM.Wilson.prior G c) (fun U V => T.density β U V • F U)
    (StepData.push_integrand h F i)
  intro U
  simp_rw [smul_eq_mul,mul_comm _ (F U),mul_assoc (F U)]
  rw [integral_const_mul]
  apply mul_nonneg (z _)
  exact sum_test (YM.Wilson.prior G c) (T.likelihood U) (T.likelihood_pos U)
    (fun u => noiseLaw T β (T.prediction U u)) r (fun _ => b _)

/-- Any lower variance bound which holds uniformly in the predictions
continues to hold under the full law, including all frame choices. -/
theorem transfer_variance (h : T.IsKernel β G) {F : Config G f → ℝ}
    (i : Integrable F (YM.Wilson.prior G f)) (z : ∀ x, 0 ≤ F x)
    {E : C(Config G c,ℝ)} (e : ∀ V, E V = T.push β F V) (p : ∀ V, 0 < E V)
    (r : C(Config G c,ℝ)) {a : ℝ}
    (b : ∀ Q : Config G c, a ≤ (covariance (YM.Wilson.prior G c) (noiseLaw T β Q)
      (noise_positive T β Q)).pair r r) :
    a ≤ (covariance (YM.Wilson.prior G c) E p).pair r r := by
  apply (variance_test_iff _ p _ _).mpr
  intro t
  apply transfer_test T h i z e
  intro Q
  exact (variance_test_iff _ (noise_positive T β _) r a).mp (b _) t

variable {A : History G} (h : A.Selected) (N p m : ℕ) (v : m < N)
  {J : Type*} [Fintype J]

theorem patch_sum (s : J → Finset (Bond (A.S.side m p)))
    (small : ∀ j, (s j).card ≤ k)
    (d : Pairwise (fun i j => Disjoint (s i) (s j)))
    (φ : J → C(Config G (A.S.side m p),ℝ)) (u : ∀ i, Uses (s i) (φ i))
    {g : C(Config G (A.S.side m p),ℝ)} (w : ∀ i, Uses (↑(s i))ᶜ g) :
    let V := fluctuations h N p m v
    exp (-(k * bondCost A m)) * ∑ i, haarVariance (YM.Wilson.prior G (A.S.side m p)) (φ i) ≤
      V.pair ((∑ i, φ i) - g) ((∑ i, φ i) - g) := by
  have a := h.represents N p (m+1) v
  have y := A.levels.fits.delayed (m+1)
  have z : 0 ≤ A.β N p (m+1) := by linarith [a.band.1]
  let T := A.levels.clock.op m p
  let β := A.β N p (m+1)
  intro V
  apply transfer_variance T (A.levels.transition_mass m p β)
    (((A.rep N p (m+1)).envelope a.good).integrable _) (law_nonneg h N p (m+1) v)
    (fun W => congrFun (h.steps N p m v).1 W) (law_positive h N p m v)
  intro Q
  have b (j : J) : LocalCost (noiseLaw T β Q) (s j) (k * bondCost A m) := by
    have r : 2*β*T.kernel.penalty ≤ bondCost A m := by
      apply mul_le_mul_of_nonneg_right _ A.levels.clock.kernel.penalty_pos.le
      unfold β
      linarith [a.band.2]
    intro X Y e
    exact (noise_cost T z Q (s j) (small j) X Y e).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))) (noise_positive T β Q Y).le)
  exact independent_floor _ (noise_positive T β Q) (fun i => noise_product T β Q (s i))
    b (fun _ _ e => Finset.disjoint_coe.mpr (d e)) u w

variable {B : Finset (Bond (A.S.side m p))}

theorem blocked_test {u : C(Config G (A.S.side m p),ℝ)} (d : LocalSum B k u) :
    let μ := YM.Wilson.prior G (A.S.side m p)
    0 ≤ ∫ x, law h N p m v x * reverseTest μ B k (bondCost A m) u x ∂μ := by
  have a := h.represents N p (m+1) v
  have y := A.levels.fits.delayed (m+1)
  have z : 0 ≤ A.β N p (m+1) := by linarith [a.band.1]
  let T := A.levels.clock.op m p
  let β := A.β N p (m+1)
  intro μ
  apply transfer_test T (A.levels.transition_mass m p β)
    (((A.rep N p (m+1)).envelope a.good).integrable _) (law_nonneg h N p (m+1) v)
    (fun W => congrFun (h.steps N p m v).1 W)
  intro Q
  have l (j) (_ : j ∈ B) : LocalCost (noiseLaw T β Q) {j} (bondCost A m) := by
    have r : 2*β*T.kernel.penalty ≤ bondCost A m := by
      apply mul_le_mul_of_nonneg_right _ A.levels.clock.kernel.penalty_pos.le
      unfold β
      linarith [a.band.2]
    intro X Y e
    have t := noise_change T z Q X Y {j} (by simpa using e)
    rw [Finset.card_singleton,Nat.cast_one,one_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr r)
      (noise_positive T β Q Y).le)
  exact product_test μ (noise_positive T β Q) (fun i _ => noise_product T β Q {i}) l d

/-- Arbitrary overlaps are allowed. The price per link is fixed before
the volume and fine cutoff are chosen. -/
theorem block_influence {u : C(Config G (A.S.side m p),ℝ)} (d : LocalSum B k u) :
    let μ := YM.Wilson.prior G (A.S.side m p)
    let P := law_positive h N p m v
    exp (-(bondCost A m)) * influences μ P B u ≤ k * costOfUpdate μ _ P B u :=
  mixture_bound _ (law_positive h N p m v) (fun _ e => blocked_test h N p m v e) d

theorem block_haar_influence {u : C(Config G (A.S.side m p),ℝ)} (d : LocalSum B k u) :
    let μ := YM.Wilson.prior G (A.S.side m p)
    let D := law h N p m v
    exp (-(bondCost A m)) * ∑ i ∈ B, mean μ D (haarLoss μ {i} u) ≤
      k * costOfUpdate μ D (law_positive h N p m v) B u :=
  mixture_lower _ (law_positive h N p m v) (fun _ e => blocked_test h N p m v e) d

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.transfer_test
#print axioms WilsonPublicCheck.Blocking.block_influence
#print axioms WilsonPublicCheck.Blocking.block_haar_influence

#print axioms WilsonPublicCheck.Blocking.noise_cost
#print axioms WilsonPublicCheck.Blocking.transfer_variance
#print axioms WilsonPublicCheck.Blocking.patch_sum
