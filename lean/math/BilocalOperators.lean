import math.BilocalLadder
import math.WordGraphs

/-!
# Closable operators for the bilocal insertions

The common dense domain consists of the algebraic span of all finite
words. The same unitary must transport both the graph on this span and
its closure. In particular the adjoint identity on the span is proved
even when the number of insertions exceeds the number of colours.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators CyclicIsometry HamiltonianDictionary

variable {I H K L : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {x : I → H} {f : Prep I → K} {g : Prep I → L} {t : ℂ}

def raising (z : Fin 2 → I) (f : Prep I → K) := operator f (create z f)

def lowering (t : ℂ) (x : I → H) (z : Fin 2 → I) (f : Prep I → K) :=
  operator f (annihilate t x z f)

structure Acts (f g : Prep I → K) (A : K →ₗ.[ℂ] K) : Prop where
  domain : A.domain = core f
  dense : Dense (A.domain : Set K)
  label : ∀ i, (f i,g i) ∈ A.graph
  stable : ∀ y : A.domain, A y ∈ core f
  closable : A.IsClosable

structure Ladders (t : ℂ) (x : I → H) (f : Prep I → K) (z : Fin 2 → I) : Prop where
  up : Acts f (create z f) (raising z f)
  down : Acts f (annihilate t x z f) (lowering t x z f)
  paired : (raising z f).IsFormalAdjoint (lowering t x z f)

def Both (A : K →ₗ.[ℂ] K) (B : L →ₗ.[ℂ] L) (T : K ≃ₗᵢ[ℂ] L) :=
  Conjugates A B T ∧ Conjugates A.closure B.closure T

variable [CompleteSpace K] [CompleteSpace L]

theorem acts {a b : Prep I → K} (u : Total f) (v : tested f a b) (p : ∀ i, a i ∈ core f) :
    Acts f a (operator f a) := by
  refine ⟨domain f a,dense u a,fun i => ?_,invariant u v p,closable u v⟩
  rw [graph u v]
  exact label _ _ _

theorem ladders (u : Total f) (v : Realizes t x f) (z : Fin 2 → I) : Ladders t x f z :=
  ⟨acts u (test z v) (fun p => Submodule.subset_span ⟨⟨p.1+1,prepend z p.2⟩,rfl⟩),
    acts u (reverse (test z v)) (in_span z t x),adjoints u (test z v)⟩

structure Intertwines (t : ℂ) (x : I → H) (f : Prep I → K) (g : Prep I → L)
    (T : K ≃ₗᵢ[ℂ] L) (z : Fin 2 → I) : Prop where
  source : Ladders t x f z
  target : Ladders t x g z
  up : Both (raising z f) (raising z g) T
  down : Both (lowering t x z f) (lowering t x z g) T

theorem transport_pair (u : Total f) (v : Realizes t x f) (s : Total g) (w : Realizes t x g)
    {T : K ≃ₗᵢ[ℂ] L} (e : ∀ i, T (f i) = g i) (z : Fin 2 → I) : Intertwines t x f g T z := by
  have a := ladders u v z
  have b := ladders s w z
  have p := WordOperators.transport u s (test z v) (test z w) e (create_map z e)
  have q := WordOperators.transport u s (reverse (test z v)) (reverse (test z w))
    e (annihilate_map z e t x)
  exact ⟨a,b,⟨p,closures p a.up.closable b.up.closable⟩,
    ⟨q,closures q a.down.closable b.down.closable⟩⟩

end
end Theory.PairRemoval
