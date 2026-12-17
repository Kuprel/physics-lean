import FromAxioms.SignalTube
import FromAxioms.SchwingerBoxes

/-!
# Testing sharp cumulants with ordinary Euclidean probes

One slot of the truncated moment is a single state evaluation against
a polynomial in the other three fields. This lets us use the time
disintegration theorem with no exchange of improper integrals.
-/
namespace FromAxioms.SignalOrdinary
open MeasureTheory Finset
open SmearFourth (Weak)
open BulkState (state algebra)
open BulkDistribution (Test Φ)
open SliceSections (insert)
open SliceIntegral (CompactTime)
open SectionDecay (Times Tests q)
open SignalPairs (Index pair)
open SignalTube (cumulant)
open ScalarTransfer (Model)
open SharpAnalytic (M tube)
open FiniteTube (axis)
noncomputable section
variable {t : ℝ} (ht : Weak t)

def defect (a b c d : algebra ht) :=
  state ht (a*b*c*d) - state ht (a*b)*state ht (c*d) -
    state ht (a*c)*state ht (b*d) - state ht (a*d)*state ht (b*c)

theorem rotate (a b c d : algebra ht) : defect ht a b c d = defect ht b c d a := by
  simp only [defect,mul_comm a b,mul_comm a c,mul_comm a d,
    show b*a*c*d = b*c*d*a by ring]
  ring

theorem linear (a b c d : algebra ht) :
    defect ht a b c d =
      state ht (a*(b*c*d - state ht (c*d) • b - state ht (b*d) • c - state ht (b*c) • d)) := by
  simp only [defect,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,← mul_assoc]
  ring

theorem slot {f : Test} (k : CompactTime f) (b c d : algebra ht)
    (h : ∀ s : ℝ, (∃ x : ℝ, f (s,x) ≠ 0) → defect ht b c d (insert ht f s) = 0) :
    defect ht (Φ ht f) b c d = 0 := by
  rw [linear,SliceIntegral.integral ht _ k]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro s
  dsimp only [Pi.zero_apply]
  by_cases a : ∃ x : ℝ, f (s,x) ≠ 0
  · rw [← linear,rotate]
    exact h s a
  push Not at a
  rw [SliceSections.zero ht f s a,zero_mul,map_zero]

theorem ordinary (F : Tests 4) (k : ∀ i, CompactTime (F i))
    (h : ∀ s : Times 4, (∀ i, ∃ x : ℝ, F i (s i,x) ≠ 0) →
      defect ht (insert ht (F 0) (s 0)) (insert ht (F 1) (s 1))
        (insert ht (F 2) (s 2)) (insert ht (F 3) (s 3)) = 0) :
    SchwingerDefect.connected ht F = 0 := by
  have e : SchwingerDefect.connected ht F =
      defect ht (Φ ht (F 0)) (Φ ht (F 1)) (Φ ht (F 2)) (Φ ht (F 3)) := by
    rw [SchwingerDefect.connected,Fin.prod_univ_four]
    change state ht (Φ ht (F 0)*Φ ht (F 1)*Φ ht (F 2)*Φ ht (F 3)) -
      (state ht (Φ ht (F 0)*Φ ht (F 1))*state ht (Φ ht (F 2)*Φ ht (F 3)) +
       state ht (Φ ht (F 0)*Φ ht (F 2))*state ht (Φ ht (F 3)*Φ ht (F 1)) +
       state ht (Φ ht (F 0)*Φ ht (F 3))*state ht (Φ ht (F 1)*Φ ht (F 2))) = _
    rw [mul_comm (Φ ht (F 3)) (Φ ht (F 1)),defect]
    ring
  rw [e]
  refine slot ht (k 0) _ _ _ fun a ha => slot ht (k 1) _ _ _ fun b hb =>
    slot ht (k 2) _ _ _ fun c hc => slot ht (k 3) _ _ _ fun d hd =>
    h ![a,b,c,d] ?_
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  exact hd

variable {ht} (A : Model ht)

theorem pair_axis {s : Times 4} (p : axis s ∈ tube 4) (F : Tests 4)
    {i j : Index} (a : i < j) :
    M A (pair (axis s) i j) (pair (q s F) i j) =
      ↑(state ht (insert ht (F i) (s i)*insert ht (F j) (s j))) := by
  have e : pair (axis s) i j = axis (pair s i j) := by funext l; fin_cases l <;> rfl
  have m := SignalTube.selected p a
  rw [e] at m
  rw [e,← SignalTube.restrict_pair,SharpEuclidean.product_test A m,Fin.prod_univ_two]
  rfl

theorem sharp (a : ∀ F, SignalPairs.connected A F = 0)
    (F : Tests 4) {s : Times 4} (p : axis s ∈ tube 4) :
    defect ht (insert ht (F 0) (s 0)) (insert ht (F 1) (s 1))
        (insert ht (F 2) (s 2)) (insert ht (F 3) (s 3)) = 0 := by
  have b := SignalTube.wick A a (q s F) p
  have e (i j : Index) (h : i < j) := pair_axis A p F h
  change cumulant A (q s F) (axis s) = 0 at b
  rw [cumulant,SignalPairs.fourth,SharpEuclidean.product_test A p,Fin.prod_univ_four,
    e 0 1 (by decide),e 2 3 (by decide),e 0 2 (by decide),e 1 3 (by decide),
    e 0 3 (by decide),e 1 2 (by decide)] at b
  apply Complex.ofReal_injective
  simpa only [defect,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_zero] using b

end
end FromAxioms.SignalOrdinary
