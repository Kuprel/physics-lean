import FromAxioms.SignalOrdinary
import FromAxioms.TimeDisintegration

/-!
# Integrating the connected Euclidean kernel

Integration in the first time variable inserts the ordinary field in
that slot. Cyclic permutation puts the next variable in front. The
identity allows a displacement of each integration coordinate.
-/
namespace FromAxioms.SignalIntegration
open MeasureTheory Complex
open SmearFourth (Weak)
open BulkState (algebra)
open BulkDistribution (Φ Test)
open SignalOrdinary (defect)
open SectionDecay (Tests Times)
open SliceIntegral (CompactTime)
noncomputable section
variable {t : ℝ} (ht : Weak t)

def read (F : Tests 4) (s : Times 4) : ℂ :=
  ↑(defect ht (SliceSections.insert ht (F 0) (s 0)) (SliceSections.insert ht (F 1) (s 1))
    (SliceSections.insert ht (F 2) (s 2)) (SliceSections.insert ht (F 3) (s 3)))

theorem zero (F : Tests 4) (s : Times 4) (i : Fin 4)
    (h : ∀ x : ℝ, F i (s i,x) = 0) : read ht F s = 0 := by
  have e := SliceSections.zero ht _ _ h
  have p : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases p with rfl|rfl|rfl|rfl <;> simp [read,defect,e]

theorem front {k : ℕ} (f : Times (k+1) → ℂ) (h : Integrable f volume) :
    Integrable (fun u : Times k => ∫ x : ℝ, f (Fin.cons x u)) volume ∧
    (∫ t, f t) = ∫ u : Times k, ∫ x : ℝ, f (Fin.cons x u) := by
  have a := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have b := a.integrable_comp_of_integrable h
  rw [Measure.volume_eq_prod] at b
  have c : Integrable (fun u : Times k => ∫ x : ℝ, f ((0 : Fin (k+1)).insertNth x u)) volume :=
    b.integral_prod_right
  simpa only [Fin.insertNth_zero'] using And.intro c (TimeFlux.fubini 0 h)

theorem iterated (f : Times 4 → ℂ) (h : Integrable f volume) :
    (∫ t, f t) = ∫ d : ℝ, ∫ c : ℝ, ∫ b : ℝ, ∫ a : ℝ, f ![a,b,c,d] := by
  obtain ⟨p,e⟩ := front f h
  obtain ⟨q,u⟩ := front _ p
  obtain ⟨r,v⟩ := front _ q
  obtain ⟨_,w⟩ := front _ r
  rw [e,u,v,w,Measure.volume_pi_eq_dirac (0 : Times 0),integral_dirac]
  have j : (0 : Times 0) = ![] := Subsingleton.elim _ _
  rw [j]
  rfl

theorem slot (f : Test) (p : CompactTime f) (r : ℝ) (a b c : algebra ht) :
    (∫ s : ℝ, (defect ht (SliceSections.insert ht f (s+r)) a b c : ℂ)) =
      ↑(defect ht a b c (Φ ht f)) := by
  conv_rhs => rw [← SignalOrdinary.rotate ht (Φ ht f)]
  rw [integral_add_right_eq_self (fun s => (defect ht (SliceSections.insert ht f s) a b c : ℂ))]
  simp_rw [SignalOrdinary.linear]
  rw [integral_complex_ofReal,← SliceIntegral.integral ht _ p]

theorem integrate (F : Tests 4) (p : ∀ i, CompactTime (F i)) (r : Times 4)
    (h : Integrable (fun s => read ht F (s+r)) volume) :
    (∫ s, read ht F (s+r)) = (SchwingerDefect.connected ht F : ℂ) := by
  rw [iterated _ h]
  simp only [read,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.tail_cons,Matrix.head_cons]
  simp_rw [slot ht _ (p 0),slot ht _ (p 1),slot ht _ (p 2),slot ht _ (p 3)]
  apply congrArg Complex.ofReal
  rw [SchwingerDefect.connected,Fin.prod_univ_four]
  symm
  change BulkState.state ht (Φ ht (F 0)*Φ ht (F 1)*Φ ht (F 2)*Φ ht (F 3)) -
    (BulkState.state ht (Φ ht (F 0)*Φ ht (F 1))*BulkState.state ht (Φ ht (F 2)*Φ ht (F 3)) +
     BulkState.state ht (Φ ht (F 0)*Φ ht (F 2))*BulkState.state ht (Φ ht (F 3)*Φ ht (F 1)) +
     BulkState.state ht (Φ ht (F 0)*Φ ht (F 3))*BulkState.state ht (Φ ht (F 1)*Φ ht (F 2))) = _
  rw [mul_comm (Φ ht (F 3)) (Φ ht (F 1)),defect]
  ring

variable {ht} (A : ScalarTransfer.Model ht)

theorem axis {s : Times 4} (p : FiniteTube.axis s ∈ SharpAnalytic.tube 4) (F : Tests 4) :
    SignalTube.cumulant A (SectionDecay.q s F) (FiniteTube.axis s) = read ht F s := by
  have e (i j : SignalPairs.Index) (h : i < j) := SignalOrdinary.pair_axis A p F h
  rw [SignalTube.cumulant,SignalPairs.fourth,SharpEuclidean.product_test A p,Fin.prod_univ_four,
    e 0 1 (by decide),e 2 3 (by decide),e 0 2 (by decide),e 1 3 (by decide),
    e 0 3 (by decide),e 1 2 (by decide)]
  simp only [read,defect,ofReal_sub,ofReal_mul]

end
end FromAxioms.SignalIntegration
