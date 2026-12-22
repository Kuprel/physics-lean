import math.TimeGram
import physics.TimeVectors

/-!
# Positivity for all Schwartz words

The two half depths adjoining the reflection plane add to the same
depth used everywhere else. A common imaginary translation identifies
the reflected concatenation exactly. Fubini gives the Gram identity
before the limit, so no exchange of singular boundary limits is needed.
-/
namespace Theory.TimeGram
open TimeGaps TimeVectors TimeBlocks SectionDecay
open SlicePath (moment reflected move)
open ScalarHamiltonian (vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open Complex MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {m n k : ℕ} {t : ℝ} {ht : Weak t}

variable (A : Model ht)

theorem unit {y : ℝ} (p : 0 < y) (F : Tests 0) :
    TimeKernel.J (kernel A 0) F y = vacuum A := by
  have h (r : Times 0) : kernel A 0 r y (q r F) = vacuum A := by
    rw [read A _ p,SliceMaps.word,List.ofFn_zero,SliceTube.empty A (below r p)]
  unfold TimeKernel.J
  simp_rw [h]
  rw [Measure.volume_pi_eq_dirac (0 : Times 0),integral_dirac]

theorem empty (F : Tests 0) : vector A 0 F = vacuum A := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto A F) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using unit A hy F

theorem scalar (r : Times k) {y : ℝ} (p : 0 < y) (F : Tests k) :
    ⟪vacuum A,kernel A k r y (q r F)⟫_ℂ = moment A (row r y F) := by
  rw [value A _ p]
  exact SlicePath.vacuum_pair A (ordered r p F)

theorem tensor (a : Times m) (b : Times n) {y : ℝ} (p : 0 < y) (F : Tests m) (G : Tests n) :
    ⟪vacuum A,kernel A (m+n) (pair a b) y (q (pair a b) (pair F G))⟫_ℂ =
      ⟪kernel A m a y (q a F),kernel A n b y (q b G)⟫_ℂ := by
  rw [scalar A _ p,combine,SlicePath.invariant,value A _ p,value A _ p]
  exact (SlicePath.gram_zero A (ordered a p F) (ordered b p G)).symm

theorem positive_depth {y : ℝ} (p : 0 < y) (u : y ≤ 1) (F : Tests m) (G : Tests n) :
    ⟪vacuum A,TimeKernel.J (kernel A (m+n)) (pair F G) y⟫_ℂ =
      ⟪TimeKernel.J (kernel A m) F y,TimeKernel.J (kernel A n) G y⟫_ℂ := by
  have h := u.trans one_le_two
  unfold TimeKernel.J
  rw [← integral_inner (TimeKernel.integrable (family A _) _ p h)]
  exact TimeBlocks.gram (TimeKernel.integrable (family A _) F p h)
    (TimeKernel.integrable (family A _) G p h) _ (fun a b => tensor A a b p F G)

theorem gram (F : Tests m) (G : Tests n) :
    ⟪vacuum A,vector A (m+n) (pair F G)⟫_ℂ = ⟪vector A m F,vector A n G⟫_ℂ := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner (tendsto A (pair F G)))
    ((tendsto A F).inner (tendsto A G)) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with y hy
  exact positive_depth A hy.1 hy.2 F G

end
end Theory.TimeGram
