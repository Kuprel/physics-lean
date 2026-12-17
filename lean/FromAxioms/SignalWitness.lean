import FromAxioms.SignalOrdinary

/-!
# Nonzero real time connected four point function

The Euclidean witness has compact, strictly ordered supports.
Translate it far enough into positive time. If real time satisfied
Wick factorization, the connected moment would vanish on every slice
of these supports, hence on the witness itself.
-/
namespace FromAxioms.SignalWitness
open Filter Topology Complex
open SmearFourth (Weak)
open BulkState (state)
open BulkDistribution (Test Plane Φ)
open ScalarTransfer (Model)
open SectionDecay (Times Tests Profiles q)
open TimeGaps (positions)
open SharpAnalytic (M tube)
open FiniteTube (axis)
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht)

theorem chamber {s : Times 4} (a : 0 < s 0) (p : StrictMono s) : axis s ∈ tube 4 := by
  intro i
  change (TimeGaps.gaps 0 (axis s) i).im < 0
  cases i using Fin.cases with
  | zero =>
    rw [TimeGaps.zero_gap,sub_zero]
    simpa [axis] using a
  | succ j =>
    rw [TimeGaps.next_gap,sub_im]
    have e := p j.castSucc_lt_succ
    simp [axis]
    linarith

theorem nonzero (hs : 2*t ≤ UniformClustering.radius) :
    ∃ F, SignalPairs.connected A F ≠ 0 := by
  by_contra! h
  obtain ⟨b,l⟩ := SchwingerBoxes.separated ht hs
  obtain ⟨R,hR,a⟩ := SliceIntegral.compact (b.compact 0)
  let z : Plane := (R+1,0)
  let F : Tests 4 := fun i => BulkTransport.translate z (b.f i)
  have k (i) : SliceIntegral.CompactTime (F i) :=
    SliceIntegral.compact ((b.compact i).comp_homeomorph (Homeomorph.subRight z))
  have e : SchwingerDefect.connected ht F = 0 := by
    refine SignalOrdinary.ordinary ht F k fun s q =>
      SignalOrdinary.sharp A h F (chamber ?_ ?_)
    · obtain ⟨x,c⟩ := q 0
      by_contra! u
      apply c
      exact a (s 0-(R+1)) (by rw [abs_of_neg (by linarith)]; linarith) (x-0)
    intro i j p
    obtain ⟨x,c⟩ := q i
    obtain ⟨y,d⟩ := q j
    have m := b.ordered i j p ((s i,x)-z) (subset_tsupport _ c) ((s j,y)-z) (subset_tsupport _ d)
    change s i - z.1 < s j - z.1 at m
    exact (sub_lt_sub_iff_right _).mp m
  rw [show SchwingerDefect.connected ht F = SchwingerDefect.connected ht b.f from
    SchwingerBoxes.translated ht b.f z] at e
  exact l.ne e

theorem centered_insert (ht : Weak t) (f : Test) {s : ℝ} (hs : 0 ≤ s) :
    state ht (SliceSections.insert ht f s) = 0 := by
  by_contra h
  obtain ⟨g,_,b⟩ := SliceApprox.approximate ht f hs 1 (sq_pos_of_ne_zero h)
  rw [mul_one] at b
  have a := BulkDistribution.cs ht (Φ ht g - SliceSections.insert ht f s) 1
  rw [mul_one,one_pow,BulkState.normalized,mul_one,map_sub,BulkDistribution.centered,
    zero_sub,neg_sq] at a
  exact b.not_ge a

theorem single (g : Profiles 1) : Set.EqOn (fun z => M A z g) (fun _ => 0) (tube 1) := by
  refine SharpLine.vertical (fun Z d w p => (SharpAnalytic.diff A p g).comp w (f := Z) (d w))
    (SharpLine.const 0) fun s p => ?_
  let F : Tests 1 := fun i => SliceMaps.choose (g i)
  have e : q s (SharpBoost.adjusted s 0 F) = g := by
    rw [SharpBoost.q_adjusted]
    exact funext fun i => Subtype.ext (SliceMaps.section_choose (g i))
  rw [← e,SharpEuclidean.product_test A p,Fin.prod_univ_one,centered_insert ht _
    (SharpWard.positive p 0).le,ofReal_zero]

theorem centered_form (F : Tests 1) : TimeBoost.form A 1 F = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (TimeBoost.boundary A F) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply MeasureTheory.integral_eq_zero_of_ae
  refine MeasureTheory.ae_of_all _ fun r => ?_
  change TimeSample.sample A (y • TimeGaps.speed) F r = 0
  rw [TimeSample.sample,TimePlane.positions]
  exact single A (q r F) (TimeGaps.below r (show 0 < y from hy))

theorem centered (f : Test) : TimeWords.W A [f] = 0 := by
  have h := centered_form A ![f]
  rw [TimeBoost.read,List.ofFn_succ,List.ofFn_zero] at h
  exact h

end
end FromAxioms.SignalWitness
