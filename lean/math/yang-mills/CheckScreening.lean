import CheckFaces
import math.WilsonAttenuation

/-!
# Information retained by one Wilson block step

The estimate is uniform in the input field, including the choice of
the frame distribution. A test is required to have zero Haar average
over each of the indicated patches, with all other variables fixed.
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

variable {β K : ℝ} {J : Type*} {k : ℕ} {B : Finset J}

structure Erased (B : Finset J) (k : ℕ) (F : C(Config G c,ℝ)) (W : Set (Bond c)) : Prop where
  patches : ∃ s : J → Finset (Bond c), Pairwise (fun i j => Disjoint (s i) (s j)) ∧
    (∀ i ∈ B, (s i).card ≤ k) ∧ (∀ i ∈ B, (s i : Set (Bond c)) ⊆ W) ∧
    (∀ i ∈ B, WilsonResampling.prior (YM.Wilson.prior G c) (s i) F = 0)

def retained (K : ℝ) (k n : ℕ) := (1 - exp (-(k * K))) ^ n

variable {F H : C(Config G c,ℝ)} {W : Set (Bond c)}

theorem noise_erased (a : 0 ≤ β) (e : 2 * β * T.kernel.penalty ≤ K)
    (b : Erased B k F W) (u : Uses Wᶜ H) (Q : Config G c) :
    0 ≤ ∫ V, noiseLaw T β Q V * retentionTest (retained K k B.card) F H V ∂YM.Wilson.prior G c := by
  obtain ⟨s,d,r,w,z⟩ := b.patches
  have t : 0 ≤ K := le_trans (by have := T.kernel.penalty_pos; positivity) e
  have l (i) (hi : i ∈ B) : LocalCost (noiseLaw T β Q) (s i) (k * K) := by
    intro X Y h
    exact (noise_cost T a Q (s i) (r i hi) X Y h).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))) (noise_positive T β Q Y).le)
  apply (retention_iff _ (noise_positive T β Q) W (retained K k B.card) F).mp _ H u
  exact patch_power _ (noise_positive T β Q) (s:=fun i => (s i : Set (Bond c)))
    (by positivity : 0 ≤ k * K) (fun _ _ h => Finset.disjoint_coe.mpr (d h))
    (fun i _ => noise_product T β Q _) l z w

theorem kernel_erased (a : 0 ≤ β) (e : 2 * β * T.kernel.penalty ≤ K)
    (b : Erased B k F W) (u : Uses Wᶜ H) (U : Config G f) :
    0 ≤ ∫ V, T.density β U V * retentionTest (retained K k B.card) F H V ∂YM.Wilson.prior G c :=
  sum_test (YM.Wilson.prior G c) (T.likelihood U) (T.likelihood_pos U)
    (fun i => noiseLaw T β (T.prediction U i)) _ (fun _ => noise_erased T a e b u _)

def pullMean (β : ℝ) (F : C(Config G c,ℝ)) (U : Config G f) :=
  ∫ V, T.density β U V * F V ∂YM.Wilson.prior G c

theorem pull_square (h : T.IsKernel β G) (a : 0 ≤ β) (e : 2 * β * T.kernel.penalty ≤ K)
    (b : Erased B k F W) (U : Config G f) :
    (pullMean T β F U)^2 ≤ retained K k B.card * pullMean T β (F*F) U := by
  let μ := YM.Wilson.prior G c
  let D : C(Config G c,ℝ) := ⟨T.density β U,kernel_continuous T β U⟩
  let x := pullMean T β F U
  let r := retained K k B.card
  have p : Uses Wᶜ (x • (1 : C(Config G c,ℝ))) := fun _ _ _ => rfl
  have v := kernel_erased T a e b p U
  let m (Z : C(Config G c,ℝ)) := mean μ D Z
  have eq (Z : C(Config G c,ℝ)) : m Z = pullMean T β Z U := by
    change _ / (∫ V, T.density β U V ∂μ) = _
    rw [h.total,div_one]
    rfl
  have y : m 1 = 1 := by
    rw [eq,pullMean]
    simp only [ContinuousMap.one_apply,mul_one,h.total]
  have u : 0 ≤ mean μ D (retentionTest r F (x • 1)) :=
    v.trans_eq (eq _).symm
  simp only [retentionTest,map_add,map_sub,map_smul,mul_smul_comm,
    mul_one,smul_eq_mul] at u
  rw [show mean μ D 1 = 1 from y,show mean μ D F = x from eq F,
    show mean μ D (F*F) = pullMean T β (F*F) U from eq _] at u
  change x^2 ≤ r * pullMean T β (F*F) U
  linarith only [u]

variable {A : History G} (h : A.Selected) (N p m : ℕ) (v : m < N)

omit h in
theorem retained_limit (k : ℕ) :
    Tendsto (retained (bondCost A m) k) atTop (𝓝 0) := by
  have a := A.levels.fits.delayed (m+1)
  have b : 0 < bondCost A m := mul_pos (by linarith : 0 < 4 * A.levels.clock.hatBeta (m+1))
    A.levels.clock.kernel.penalty_pos
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    (sub_lt_self _ (exp_pos _))

include h v in
theorem step_cost :
    0 ≤ A.β N p (m+1) ∧
      2 * A.β N p (m+1) * (A.levels.clock.op m p).kernel.penalty ≤ bondCost A m := by
  have a := A.levels.fits.delayed (m+1)
  have b := h.represents N p (m+1) v
  refine ⟨by linarith [b.band.1],?_⟩
  apply mul_le_mul_of_nonneg_right _ A.levels.clock.kernel.penalty_pos.le
  linarith [b.band.2]

variable {Z : C(Config G (A.S.side m p),ℝ)} {R : Set (Bond (A.S.side m p))}

include h v in
theorem selected_square (b : Erased B k Z R) (U : Config G (A.S.side (m+1) p)) :
    let pull := pullMean (A.levels.clock.op m p) (A.β N p (m+1))
    (pull Z U)^2 ≤ retained (bondCost A m) k B.card * pull (Z*Z) U :=
  pull_square _ (A.levels.transition_mass ..) (step_cost h N p m v).1 (step_cost h N p m v).2 b U

theorem selected_retention (b : Erased B k Z R) :
    let μ := YM.Wilson.prior G (A.S.side m p)
    let D := law h N p m v
    let Y := resample μ D (law_positive h N p m v) R Z
    mean μ D (Y*Y) ≤ retained (bondCost A m) k B.card * mean μ D (Z*Z) := by
  intro μ D Y
  apply (retention_iff μ (law_positive h N p m v) R _ Z).mpr
  intro H u
  apply transfer_test _ (A.levels.transition_mass m p (A.β N p (m+1)))
    (((A.rep N p (m+1)).envelope (h.represents N p (m+1) v).good).integrable _)
    (law_nonneg h N p (m+1) v) (fun V => congrFun (h.steps N p m v).1 V)
  exact noise_erased _ (step_cost h N p m v).1 (step_cost h N p m v).2 b u

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.retained_limit
#print axioms WilsonPublicCheck.Blocking.selected_square
#print axioms WilsonPublicCheck.Blocking.selected_retention
