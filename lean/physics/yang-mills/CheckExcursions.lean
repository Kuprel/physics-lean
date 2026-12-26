import CheckStrip
import math.WilsonWalkPatches
import math.WilsonCheckFacts

/-!
# Positive probability of cancellation on a fixed strip

Any tuple of loop products can be prescribed by changing one bond
per square. The other links, including every stem, can be identities.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonWalk
namespace Blocking
open YM YM.Lattice YM.Wilson
open scoped Classical

variable {G : Gauge} {c : Side}

open WilsonResampling
variable {k : ℕ}

theorem stem_value (a : k < c.val) (x : Site c) (U : Config G c)
    {j : ℕ} (b : j ≤ k) :
    travel U x (stem j) = stemValue (U ∘ strip a x) j := by
  induction j with
  | zero => rfl
  | succ j h =>
    rw [stem,travel_append,stem_stop,h (by omega),stemValue,dite_eq_left (by omega)]
    simp only [travel,Step.pos_read,mul_one]
    rfl

theorem tile_value (x : Site c) (U : Config G c) :
    travel U x (square 1 2) = U (tile x 1) * U (tile x 2) * (U (tile x 3))⁻¹ *
      (U (tile x 4))⁻¹ := by
  change _ = U (x,1) * U (x+step 1,2) * (U (x+step 2,1))⁻¹ * (U (x,2))⁻¹
  simp only [square,travel,Step.pos_read,Step.neg_read,Step.vec_neg,Step.vec_pos,mul_one,mul_assoc]
  congr 4 <;> abel_nf

theorem strip_value (a : k < c.val) (x : Site c) (U : Config G c) (i : Fin k) :
    travel U x (excursion i.val) = loops (U ∘ strip a x) i := by
  rw [excursion_product,stem_value a x U i.isLt.le,tile_value]
  rfl

theorem strip_turns (s : G.Simple) :
    ∃ k : ℕ, 0 < k ∧ ∃ F : C(Strip k → G.El,ℝ), (∃ V, 0 < F V) ∧
      (∀ V, F V ∈ Icc 0 1) ∧ ∀ (n : Side) (a : k < n.val) (x : Site n) (U : Config G n),
        Turns (colorWalk U) x (duration k) (onPatch (strip a x) F U) := by
  obtain ⟨m,p,H,δ,b,d,h⟩ := adjoint_turns s
  obtain ⟨V,q⟩ := realize_loops H
  refine ⟨m,p,δ.comp (loopMap m G.El),⟨V,?_⟩,fun W => d _,?_⟩
  · change 0 < δ (loops V)
    rwa [q]
  intro n a x U v
  obtain ⟨i,j⟩ := h (loops (U ∘ strip a x)) v
  refine ⟨_,?_,j⟩
  have e := color_route x U (excursion i.val) v
  rw [excursion_stop,strip_value a,excursion_length] at e
  exact e.pad (by unfold duration; omega)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.realize_loops
#print axioms WilsonPublicCheck.Blocking.strip_value
#print axioms WilsonPublicCheck.Blocking.strip_turns
