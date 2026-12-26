import YangMills.PerturbativeMatching
import math.WilsonPatchLoss

/-!
# Uniform local randomness in the actual blocked Wilson law

At any fixed level strictly below the fine cutoff, the last block
kernel supplies noise independently on all bonds, conditional on its
prediction. This bounds likelihood ratios on any fixed patch uniformly
over the original cutoff and over the period.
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

abbrev Bond (n : Side) := Edge (YM.Lattice.Site n)

variable {β : ℝ}

theorem penalty_change (a : 0 ≤ β) (u v : G.El) :
    T.penaltyWeight β u ≤ exp (2*β*T.kernel.penalty) * T.penaltyWeight β v := by
  rw [StepData.penaltyWeight,StepData.penaltyWeight,← exp_add,exp_le_exp]
  have b := mul_nonneg a T.kernel.penalty_pos.le
  linarith only [mul_nonneg b (G.price_range u).1,
    mul_le_mul_of_nonneg_left (G.price_range v).2 b]

theorem noise_change (a : 0 ≤ β) (Q V W : Config G c) (s : Finset (Bond c))
    (h : EqOn V W (↑s)ᶜ) :
    T.noise β Q V ≤ exp (s.card * (2*β*T.kernel.penalty)) * T.noise β Q W := by
  apply local_product s
  · intro i
    exact mul_nonneg (inv_pos.mpr (T.penaltyZ_pos _)).le (exp_pos _).le
  · intro i _
    rw [mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (penalty_change T a _ _)
      (inv_pos.mpr (T.penaltyZ_pos _)).le
  · intro i b
    rw [h (mem_compl b)]

theorem kernel_change (a : 0 ≤ β) (U : Config G f) (V W : Config G c)
    (s : Finset (Bond c)) (h : EqOn V W (↑s)ᶜ) :
    T.density β U V ≤ exp (s.card * (2*β*T.kernel.penalty)) * T.density β U W := by
  rw [StepData.density,StepData.density,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (noise_change T a _ V W s h) (T.likelihood_pos _ _)

theorem kernel_continuous (β : ℝ) (U : Config G f) : Continuous (T.density β U) := by
  have z (t : T.Choices) :
      Continuous (fun V : Config G c => T.noise β (T.prediction U t) V) := by
    let u := fun V : Config G c => (T.prediction U t, V)
    have hu : Continuous u := continuous_const.prodMk continuous_id
    have ht := (T.noise_cont (G:=G) β).comp hu
    exact ht
  have s (t : T.Choices) (_ : t ∈ (Finset.univ : Finset T.Choices)) :
      Continuous (fun V : Config G c => T.likelihood U t * T.noise β (T.prediction U t) V) :=
    continuous_const.mul (z t)
  have b := continuous_finsetSum Finset.univ s
  exact b

theorem push_continuous (h : T.IsKernel β G) {F : Config G f → ℝ}
    (i : Integrable F (YM.Wilson.prior G f)) :
    Continuous (T.push β F) := by
  obtain ⟨C,b⟩ := h.bound
  unfold StepData.push
  refine continuous_of_dominated ?_ ?_ (i.norm.const_mul C) ?_
  · exact fun V => (StepData.push_slice h V F i).aestronglyMeasurable
  · intro V
    apply Eventually.of_forall
    intro U
    rw [norm_smul,Real.norm_of_nonneg (h.positive U V)]
    exact mul_le_mul_of_nonneg_right (b U V) (norm_nonneg _)
  · apply Eventually.of_forall
    intro U
    exact (kernel_continuous T β U).smul continuous_const

theorem push_change (h : T.IsKernel β G) (a : 0 ≤ β) {F : Config G f → ℝ}
    (i : Integrable F (YM.Wilson.prior G f)) (z : ∀ x, 0 ≤ F x)
    (s : Finset (Bond c)) (V W : Config G c) (e : EqOn V W (↑s)ᶜ) :
    T.push β F V ≤ exp (s.card * (2*β*T.kernel.penalty)) * T.push β F W := by
  unfold StepData.push
  rw [← integral_const_mul]
  apply integral_mono (StepData.push_slice h V F i) ((StepData.push_slice h W F i).const_mul _)
  intro U
  simp only [smul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernel_change T a U V W s e) (z _)

variable {A : History G} (h : A.Selected) (N p m : ℕ)
include h

theorem law_nonneg (v : m ≤ N) (V : Config G (A.S.side m p)) :
    0 ≤ (A.rep N p m).eval V := by
  induction v using Nat.decreasingInduction with
  | self =>
    rw [(h.starts N p).2]
    exact (bare_pos _ _).le
  | of_succ k hk ih =>
    rw [(h.steps N p k hk).1]
    apply integral_nonneg
    intro U
    exact mul_nonneg (StepData.density_positive ..) (ih U)

theorem law_continuous (v : m < N) : Continuous (A.rep N p m).eval := by
  rw [(h.steps N p m v).1]
  exact push_continuous _ (A.levels.transition_mass ..)
    (((A.rep N p (m+1)).envelope (h.represents _ _ _ v).good).integrable _)

def law (v : m < N) : C(Config G (A.S.side m p),ℝ) :=
  ⟨(A.rep N p m).eval,law_continuous h N p m v⟩

/-- Cost per changed bond at level m. Neither the finest level N nor
the volume p occurs in this expression. -/
def bondCost (A : History G) (m : ℕ) :=
  4 * A.levels.clock.hatBeta (m+1) * A.levels.clock.kernel.penalty

theorem local_cost (v : m < N) (s : Finset (Bond (A.S.side m p))) :
    LocalCost (law h N p m v) s (s.card * bondCost A m) := by
  intro V W e
  have a := h.represents N p (m+1) v
  have y := A.levels.fits.delayed (m+1)
  have z : 0 ≤ A.β N p (m+1) := by linarith [a.band.1]
  have k : 2*A.β N p (m+1)*(A.levels.clock.op m p).kernel.penalty ≤ bondCost A m := by
    apply mul_le_mul_of_nonneg_right _ A.levels.clock.kernel.penalty_pos.le
    linarith [a.band.2]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _)))
    (law_nonneg h N p m v.le W))
  change (A.rep N p m).eval V ≤ _ * (A.rep N p m).eval W
  rw [(h.steps N p m v).1]
  exact push_change _ (A.levels.transition_mass ..) z
    (((A.rep N p (m+1)).envelope a.good).integrable _) (law_nonneg h N p (m+1) v) s V W e

theorem law_positive (v : m < N) (V : Config G (A.S.side m p)) :
    0 < law h N p m v V := by
  by_contra! b
  have a : ∀ U, (A.rep N p m).eval U ≤ 0 := by
    intro U
    apply (local_cost h N p m v Finset.univ U V (by simp [EqOn])).trans
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le b
  have u := integral_nonpos (μ:=YM.Wilson.prior G (A.S.side m p)) a
  rw [A.partition_eq h N p m v.le] at u
  exact (YM.Wilson.partition_pos _).not_ge u

omit h in
theorem prior_left (n : Side) : (YM.Wilson.prior G n).IsMulLeftInvariant := by
  unfold YM.Wilson.prior
  infer_instance

omit h in
theorem prior_right (n : Side) : (YM.Wilson.prior G n).IsMulRightInvariant := by
  unfold YM.Wilson.prior
  infer_instance

attribute [local instance] prior_left prior_right

abbrev fluctuations (v : m < N) :=
  covariance (YM.Wilson.prior G (A.S.side m p)) (law h N p m v) (law_positive h N p m v)

theorem patch_loss (v : m < N) (s : Finset (Bond (A.S.side m p)))
    {f : C(Config G (A.S.side m p),ℝ)} (u : Uses s f) :
    exp (-(s.card * bondCost A m)) * (fluctuations h N p m v).pair f f ≤
      costOfUpdate (YM.Wilson.prior G (A.S.side m p)) (law h N p m v)
        (law_positive h N p m v) s f := by
  exact (local_cost h N p m v s).local_loss _ _ u

/-- For any fixed level and any finite patch size there is a single
contraction factor below one. The second observable can depend on
arbitrarily many links outside the patch. -/
theorem uniform_patch (k : ℕ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (N p : ℕ) (v : m < N) (s : Finset (Bond (A.S.side m p))), s.card ≤ k →
        ∀ f g : C(Config G (A.S.side m p),ℝ), Uses s f → Uses (↑s)ᶜ g →
          let V := fluctuations h N p m v
          (V.pair f g)^2 ≤ ρ * V.pair f f * V.pair g g := by
  have b : 0 < bondCost A m := by
    have a := A.levels.fits.delayed (m+1)
    unfold bondCost
    exact mul_pos (by linarith) A.levels.clock.kernel.penalty_pos
  refine ⟨1-exp (-(k * bondCost A m)),sub_nonneg.mpr (exp_le_one_iff.mpr ?_),
    sub_lt_self _ (exp_pos _),?_⟩
  · exact neg_nonpos.mpr (by positivity)
  intro N p v s d f g u w V
  apply ((local_cost h N p m v s).correlation _ (law_positive h N p m v) u w).trans
  apply mul_le_mul_of_nonneg_right _ (V.nonneg _)
  apply mul_le_mul_of_nonneg_right _ (V.nonneg _)
  apply sub_le_sub_left
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast d) b.le))

open YangMills.PerturbativeMatching

omit h in
/-- The witnesses are taken from the specified matching construction.
The correlation estimate concerns its actual blocked measures at
every fixed scale. -/
theorem matched_patch {g : GaugeGroup} {R : YangMills.Wilson.Construction g}
    (M : MatchedRun R) :
    ∃ C : YM.Family g.core, ∃ e : wilsonFamily C = R.family,
      NativeCoordinates C (e.symm ▸ M.lattice) ∧
      ∃ a : C.Makes, ∀ m k : ℕ, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (N p : ℕ) (v : m < N) (s : Finset (Bond (C.side m p))), s.card ≤ k →
          ∀ f z : C(Config g.core (C.side m p),ℝ), Uses s f → Uses (↑s)ᶜ z →
            let V := fluctuations a.wilson N p m v
            (V.pair f z)^2 ≤ ρ * V.pair f f * V.pair z z := by
  obtain ⟨C,e,a,b⟩ := M.admissible
  exact ⟨C,e,b,a,fun m k => uniform_patch a.wilson m k⟩

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.local_cost
#print axioms WilsonPublicCheck.Blocking.law_positive
#print axioms WilsonPublicCheck.Blocking.patch_loss
#print axioms WilsonPublicCheck.Blocking.uniform_patch
#print axioms WilsonPublicCheck.Blocking.matched_patch
