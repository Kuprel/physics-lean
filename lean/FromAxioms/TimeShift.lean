import FromAxioms.TimeBoost

/-!
# Real translations of field words

External time translation acts by the actual unitary group of the
transfer Hamiltonian. This holds in norm for every spacetime test
without any support restrictions.
-/
namespace FromAxioms.TimeShift
open Filter Topology MeasureTheory Function Complex
open TimeGaps (positions Points sequence)
open SectionDecay (Profiles Times Tests q)
open SharpAnalytic (M tube)
open ScalarTransfer (Model)
open ScalarHamiltonian (vacuum realTime)
open SmearFourth (Weak)
open SliceRun (Row stage run)
open SlicePath (ket path Origin)
open BulkDistribution (Test)
open SchwartzMoves (move)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht)

theorem sequence_add (z : Points k) (g : Profiles k) (a : ℂ) :
    sequence (fun i => z i+a) g = SlicePath.move a (sequence z g) := by
  simp only [TimeGaps.sequence,SlicePath.move,List.map_ofFn,comp_def]

theorem common {z u : Points k} (p : z ∈ tube k) (b : u ∈ tube k) (g : Profiles k)
    (a : ℂ) (e : ∀ i, u i = z i+a) :
    M A u g = M A z g := by
  rw [SharpAnalytic.equal A p,SharpAnalytic.equal A b,funext e,sequence_add,SlicePath.invariant]

theorem change_origin (s : ℝ) (w : Row) (p : Origin 0 w) (h : Origin (-(s:ℂ)) w) :
    ket A (-(s:ℂ)) w = (realTime A).U s (ket A 0 w) := by
  have e (n : ℕ) : stage A n (path (-(s:ℂ)) w) =
      ComplexClock.E A s (stage A n (path 0 w)) := by
    match w with
    | [] => exact (ComplexClock.stationary A _).symm
    | (z,f)::v =>
      let x := SliceInsertion.op f A n (stage A n (path z v))
      have b : z - -(s:ℂ) = (s:ℂ) + (z-0) := by ring
      exact (congrArg (fun a => ComplexClock.E A a x) b).trans
        (ComplexClock.add A (by simp) ((SlicePath.origin ..).mp p).1.nonpos x)
  have a := tendsto_nhds_unique (SliceRun.limit A h)
    ((((ComplexClock.E A s).continuous.tendsto _).comp (SliceRun.limit A p)).congr
      fun n => (e n).symm)
  exact a.trans (ComplexClock.real A s _)

def tests (a : Times k) (F : Tests k) : Tests k := fun i => move (a i,0) (F i)

theorem test_cont (F : Tests k) : Continuous (fun a => tests a F) :=
  continuous_pi fun i => (SchwartzMoves.orbit (F i)).comp ((continuous_apply i).prodMk continuous_const)

theorem restrict (a r : Times k) (F : Tests k) : q (r+a) (tests a F) = q r F := by
  funext i
  refine SharpBoost.restrict_eq _ _ _ _ (fun x => ?_)
  change F i (r i + a i - a i,x-0) = _
  rw [add_sub_cancel_right,sub_zero]

theorem row (r : Times k) (s : ℝ) (y : ℝ) (F : Tests k) :
    TimeGram.row (r+fun _ => s) y (tests (fun _ => s) F) =
      SlicePath.move s (TimeGram.row r y F) := by
  rw [TimeGram.row,restrict,TimeGram.row,← sequence_add]
  have e : positions (r+fun _ => s) y = fun i => positions r y i+s := by
    funext i
    simp only [positions,TimeGaps.line,Pi.add_apply,ofReal_add]
    ring
  rw [e]

theorem shifted (r : Times k) (s : ℝ) {y : ℝ} (p : 0 < y) (F : Tests k) :
    TimeVectors.kernel A k (r+fun _ => s) y (q (r+fun _ => s) (tests (fun _ => s) F)) =
      (realTime A).U s (TimeVectors.kernel A k r y (q r F)) := by
  rw [TimeVectors.value A _ p,TimeVectors.value A _ p]
  change ket A 0 (TimeGram.row _ y _) = (realTime A).U s (ket A 0 (TimeGram.row r y F))
  have h := TimeGram.ordered (r+fun _ => s) p (tests (fun _ => s) F)
  have e : path 0 (SlicePath.move s (TimeGram.row r y F)) =
      path (-(s:ℂ)) (TimeGram.row r y F) := by
    simpa only [neg_add_cancel] using SlicePath.translate (s:ℂ) (-(s:ℂ)) (TimeGram.row r y F)
  rw [row,Origin,e] at h
  rw [row,← change_origin A s _ (TimeGram.ordered r p F) h,ket,e]
  rfl

theorem smeared (F : Tests k) (s : ℝ) {y : ℝ} (p : 0 < y) (u : y ≤ 2) :
    TimeKernel.J (TimeVectors.kernel A k) (tests (fun _ => s) F) y =
      (realTime A).U s (TimeKernel.J (TimeVectors.kernel A k) F y) := by
  let U := ((realTime A).U s).toLinearIsometry.toContinuousLinearMap
  rw [TimeKernel.J,TimeKernel.J,← integral_add_right_eq_self _ (fun _ : Fin k => s)]
  simp_rw [shifted A _ s p]
  exact U.integral_comp_comm (TimeKernel.integrable (TimeVectors.family A k) F p u)

theorem vector (F : Tests k) (s : ℝ) :
    TimeVectors.vector A k (tests (fun _ => s) F) = (realTime A).U s (TimeVectors.vector A k F) := by
  refine tendsto_nhds_unique_of_eventuallyEq (TimeVectors.tendsto A _)
    ((((realTime A).U s).continuous.tendsto _).comp (TimeVectors.tendsto A F)) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_two : (0:ℝ) < 2)] with y hy
  exact smeared A F s hy.1 hy.2

theorem word (w : List Test) (s : ℝ) :
    TimeWords.word A (w.map (move (s,0))) = (realTime A).U s (TimeWords.word A w) := by
  have e := vector A w.get s
  rw [← TimeWords.tensor,← TimeWords.tensor,List.ofFn_get] at e
  have h : List.ofFn (tests (fun _ => s) w.get) = w.map (move (s,0)) := by
    simpa only [List.ofFn_get] using! (List.map_ofFn (g := move (s,0)) (f := w.get)).symm
  rw [h] at e
  exact e

theorem invariant (w : List Test) (s : ℝ) :
    TimeWords.W A (w.map (move (s,0))) = TimeWords.W A w := by
  rw [TimeWords.W,TimeWords.W,word,Stone.move,ScalarHamiltonian.stationary]

end
end FromAxioms.TimeShift
