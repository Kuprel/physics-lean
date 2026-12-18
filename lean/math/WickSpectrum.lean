import math.ConeSpectrum
import math.GaussianBlocks

/-!
# Positive energy for a Gaussian vacuum

Translate the final block of an ordered correlation. Only contractions
from the first block to the last need a spectrum estimate. The reverse
order would have the opposite sign, so the proof tracks the order of
the surviving letters throughout Wick contraction.
-/
namespace Theory.ConeSpectrum
noncomputable section
open FreeField WightmanDomain TranslationAlgebra ConnectedSpectrum

variable {T : Type*} (B : Parameter → T → T → ℂ)

private def forward (i j : T) := Supported (fun L => B L i j)

private theorem contracts {W : Parameter → List T → ℂ}
    (h : ∀ s, List.Pairwise (forward B) s → Supported (fun L => W L s))
    (i : T) (p l : List T) (e : List.Pairwise (forward B) (i :: (p ++ l))) :
    Supported (fun L => contract (B L) i (W L) p l) := by
  induction l generalizing p with
  | nil => exact constant 0
  | cons j l ih =>
    have ⟨a,b⟩ := List.pairwise_cons.mp e
    have v : Supported (fun L => B L i j) := a j (by simp)
    have sub : (p ++ l).Sublist (p ++ j :: l) :=
      (List.Sublist.cons j (List.Sublist.refl l)).append_left p
    exact (v.mul (h _ (b.sublist sub))).add (ih (p++[j]) (by simpa using e))

theorem wick_supported (s : List T)
    (e : s.Pairwise (fun i j => Supported (fun L => B L i j))) :
    Supported (fun L => wick (B L) s) := by
  suffices ∀ (n : ℕ) (l : List T), l.Pairwise (forward B) →
      Supported (fun L => pair (B L) n l) from this _ _ e
  intro n
  induction n with
  | zero => exact fun _ _ => constant 1
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact constant 1
    | cons i l => exact contracts B (W := fun L => pair (B L) n) ih i [] l h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MulAction Shift T] (f : T → H)
  (unit : ∀ (g : Shift) i j, inner ℂ (f (g • i)) (f (g • j)) = inner ℂ (f i) (f j))
  (cross : ∀ i j, Supported (fun L => inner ℂ (f i) (f (Multiplicative.ofAdd L • j))))

include unit cross in
theorem gaussian_supported (l r : List T) :
    Supported (fun L => (gaussian f).W (l ++ r.map (Multiplicative.ofAdd L • ·))) := by
  simp_rw [GaussianBlocks.split f]
  apply wick_supported
  rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨List.pairwise_of_forall_mem_list (fun i _ j _ => constant (inner ℂ (f i) (f j))),?_,?_⟩
  · apply List.pairwise_of_forall_mem_list
    intro i _ j _
    change Supported (fun L => inner ℂ (f (Multiplicative.ofAdd L • i))
      (f (Multiplicative.ofAdd L • j)))
    simp_rw [unit]
    exact constant _
  · intro i hi j hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hj
    exact cross k m

include unit cross in
theorem gaussian_spectrum : WordReadings.distributional (gaussian f) :=
  fun l _ loc => (gaussian_supported f unit cross l.reverse l).off_cone loc

end
end Theory.ConeSpectrum
