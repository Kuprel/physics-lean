import math.VacuumRestriction

/-!
# Two blocks in a Gaussian correlation

Tag the two blocks before applying a varying transformation to the
second one. The word then stays fixed while its contractions vary.
-/
namespace Theory.GaussianBlocks
noncomputable section
open Filter Topology WightmanDomain
open scoped InnerProductSpace

variable {T H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

def contraction (f : T → H) (u : T → T) (i j : T ⊕ T) :=
  inner ℂ (f (Sum.elim id u i)) (f (Sum.elim id u j))

theorem split (f : T → H) (u : T → T) (l r : List T) :
    (gaussian f).W (l ++ r.map u) =
      FreeField.wick (contraction f u) (l.map Sum.inl ++ r.map Sum.inr) := by
  rw [gaussian_wick,show contraction f u = (fun i j => inner ℂ (f (Sum.elim id u i))
    (f (Sum.elim id u j))) from rfl,
    ← FreeField.wick_map (Sum.elim id u) (fun i j => inner ℂ (f i) (f j))]
  simp [List.map_map,Function.comp_def]

theorem continuous {G : Type*} [TopologicalSpace G] (f : T → H) (u : G → T → T)
    (c : ∀ i, Continuous (fun g => f (u g i))) (l r : List T) :
    Continuous (fun g => (gaussian f).W (l ++ r.map (u g))) := by
  simp_rw [split]
  have e (i : T ⊕ T) : Continuous (fun g => f (Sum.elim id (u g) i)) := by
    cases i with
    | inl i => exact continuous_const (X := G) (y := f i)
    | inr i => exact c i
  apply continuous_iff_continuousAt.mpr
  intro g
  exact FreeField.wick_limit (A := fun b => contraction f (u b))
    (B := contraction f (u g)) (fun i j => ((e i).inner (e j)).tendsto g) _

end
end Theory.GaussianBlocks
