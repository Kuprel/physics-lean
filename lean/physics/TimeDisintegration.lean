import math.TimeFlux
import physics.SliceIntegral
import physics.SliceMaps

/-!
# Euclidean correlation functions by disintegration in time

The integral formula holds without time ordering. Compact time supports
suffice and no spatial compactness is needed. A fixed observable may
remain inside the expectation throughout.
-/
namespace Theory.TimeDisintegration
open Filter Topology MeasureTheory Finset Complex
open BulkDistribution (Test Φ Bounded)
open BulkState (state algebra)
open SmearFourth (Weak)
open SliceIntegral (CompactTime)
open SectionDecay (Times Tests)
noncomputable section
variable {k : ℕ} {t : ℝ} (ht : Weak t)

def row (F : Tests k) (s : Times k) (i : Fin k) := SliceSections.insert ht (F i) (s i)

theorem bounded (F : Tests k) (B : Finset (Fin k)) :
    Bounded ht (fun s => ∏ i ∈ B, row ht F s i) := by
  induction B using Finset.induction_on with
  | empty => simpa using (Bounded.const (Y := Times k) ht 1)
  | @insert i B h ih =>
    simp only [prod_insert h]
    have c : Continuous (fun s : Times k => SliceSections.sectionAt (s i) (F i)) :=
      (SliceSections.continuous_time (F i)).comp (continuous_apply i)
    have b := SliceField.bounded_field ht c (fun s => s i)
    have m := Bounded.mul ht b ih
    exact m

theorem continuous (F : Tests k) (B : Finset (Fin k)) (a : algebra ht) :
    Continuous (fun s => state ht (a * ∏ i ∈ B, row ht F s i)) := by
  induction B using Finset.induction_on generalizing a with
  | empty => simp only [prod_empty,mul_one]; exact continuous_const
  | @insert i B h ih =>
    apply continuous_iff_continuousAt.mpr
    intro s
    have c := SliceField.small ht (Bounded.mul ht (Bounded.const ht a) (bounded ht F B)) s
      (continuous_apply i) ((SliceSections.continuous_time (F i)).comp (continuous_apply i))
    have p := c.add ((ih (a * row ht F s i)).tendsto s)
    simp only [zero_add] at p
    simp only [prod_insert h]
    rw [ContinuousAt,← mul_assoc a (row ht F s i)]
    apply p.congr
    intro u
    simp only [← map_add]
    apply congrArg (state ht)
    simp only [row,SliceSections.insert,Function.comp_apply]
    ring

def value (F : Tests k) (a : algebra ht) (s : Times k) :=
  (state ht (a * ∏ i, row ht F s i) : ℂ)

theorem absent {F : Tests k} (a : algebra ht) {s : Times k} {i : Fin k}
    (p : ∀ x : ℝ, F i (s i,x) = 0) : value ht F a s = 0 := by
  have e : row ht F s i = 0 := SliceSections.zero ht (F i) _ p
  rw [value,prod_eq_zero (mem_univ i) e,mul_zero,map_zero,ofReal_zero]

theorem integrable {F : Tests k} (c : ∀ i, CompactTime (F i)) (a : algebra ht) :
    Integrable (value ht F a) volume := by
  choose R p d using c
  apply (continuous_ofReal.comp (continuous ht F univ a)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Times k) ‖R‖)
  intro s b
  have u : ∃ i, R i < |s i| := by
    by_contra! q
    apply b
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact (q i).trans ((le_abs_self _).trans (by simpa using norm_le_pi_norm R i))
  obtain ⟨i,h⟩ := u
  exact absent ht (F := F) a (s := s) (i := i) (d i _ h)

theorem step (F : Tests (k+1)) (a : algebra ht) (c : CompactTime (F 0)) (s : Times k) :
    (∫ x : ℝ, value ht F a ((0 : Fin (k+1)).insertNth x s)) =
      value ht (fun i => F i.succ) (a*Φ ht (F 0)) s := by
  let b := ∏ i, SliceSections.insert ht (F i.succ) (s i)
  have e (x : ℝ) : value ht F a ((0 : Fin (k+1)).insertNth x s) =
      (state ht (SliceSections.insert ht (F 0) x * (a*b)) : ℂ) := by
    simp only [value,Fin.prod_univ_succ,Fin.insertNth_zero,row,Fin.cons_zero,Fin.cons_succ]
    rw [mul_left_comm]
    rfl
  simp_rw [e]
  rw [integral_complex_ofReal,← SliceIntegral.integral ht _ c]
  change (state ht (Φ ht (F 0)*(a*b)) : ℂ) = ↑(state ht (a*Φ ht (F 0)*b))
  rw [mul_left_comm,← mul_assoc]

theorem equality {F : Tests k} (c : ∀ i, CompactTime (F i)) (a : algebra ht) :
    (∫ s, value ht F a s) = ↑(state ht (a * ∏ i, Φ ht (F i))) := by
  induction k generalizing a with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (0 : Times 0),integral_dirac]
    simp [value]
  | succ k ih =>
    rw [TimeFlux.fubini 0 (integrable ht c a),Fin.prod_univ_succ,← mul_assoc]
    simp_rw [step ht F a (c 0)]
    exact ih (F := fun i => F i.succ) (fun i => c i.succ) _

end
end Theory.TimeDisintegration
