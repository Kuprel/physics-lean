import math.OrderedTests
import math.TimeEdge
import math.HamiltonianDictionary

/-!
# Recovering unordered words from time-ordered source responses

The key is to allow an arbitrary time translation before the word.
After a late insertion at t, choose the translation of the shorter
word to be −t. This cancels the inner time group, leaving a single
positive-frequency coefficient. Its values on the short interval
for the late insertion determine every real time, in either order.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open CyclicDictionary HamiltonianDictionary Set Topology MeasureTheory
open scoped InnerProductSpace

variable {X H K I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K} {F : Stone.Flow H} {G : Stone.Flow K}
    {v : H} {w : K} {P : H →L[ℂ] ℂ} {Q : K →L[ℂ] ℂ}
    {a b : ℝ} {D : Set X} {d : I → X}

def observe (A : X → H →L[ℂ] H) (d : I → X) (i : I) (x : H) := A (d i) x

def alphabet (F : Stone.Flow H) (A : X → H →L[ℂ] H) (d : I → X) :=
  act (action F) (observe A d)

theorem Tests.words (ha : Continuous A) (hb : Continuous B)
    (hf : TimeEdge.Admissible F) (hg : TimeEdge.Admissible G)
    (hv : ∀ t, F.U t v = v) (hw : ∀ t, G.U t w = w)
    (hd : ∀ i, D ∈ 𝓝 (d i)) (hab : a < b)
    (e : Tests (Ioo a b ×ˢ D) F A v P G B w Q) (l : List (ℝ ⊕ I)) (s : ℝ) :
    P (F.U s (word (alphabet F A d) v l)) = Q (G.U s (word (alphabet G B d) w l)) := by
  induction l generalizing b P Q s with
  | nil => rw [word, word, hv, hw]; exact e.initial
  | cons i l ih =>
    let x := word (alphabet F A d) v l
    let y := word (alphabet G B d) w l
    cases i with
    | inl t =>
      change P (F.U s (F.U t x)) = Q (G.U s (G.U t y))
      rw [← F.add, ← G.add]
      exact ih hab e (s+t)
    | inr i =>
      change P (F.U s (A (d i) x)) = Q (G.U s (B (d i) y))
      obtain ⟨c,ac,cb⟩ := exists_between hab
      apply TimeEdge.compare hf hg cb _ s
      intro t ht
      have k := ih ac (e.insert ha hb ac ht (hd i)) (-t)
      rw [insert_apply,insert_apply, ← F.add, ← G.add, add_neg_cancel, F.zero, G.zero] at k
      exact k

theorem LocalAgreement.words (ha : Continuous A) (hb : Continuous B)
    (hf : TimeEdge.Admissible F) (hg : TimeEdge.Admissible G)
    (hv : ∀ t, F.U t v = v) (hw : ∀ t, G.U t w = w)
    (hd : ∀ i, D ∈ 𝓝 (d i)) (hab : a < b)
    (e : LocalAgreement (Ioo a b ×ˢ D) (functional F A v) (functional G B w))
    (l : List (ℝ ⊕ I)) :
    response (alphabet F A d) v l = response (alphabet G B d) w l := by
  have h := Tests.words ha hb hf hg hv hw hd hab (e.tests ha hb) l 0
  rw [F.zero, G.zero] at h
  exact h

end
end Theory.SpatialSource
