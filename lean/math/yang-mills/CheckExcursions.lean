import CheckStrip
import math.WilsonWalkPatches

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

section
variable {L : Type} [Group L]

def stemValue (V : Strip k → L) : ℕ → L
  | 0 => 1
  | i+1 => stemValue V i * if p : i < k then V (⟨i,p⟩,0) else 1

def loops (V : Strip k → L) (i : Fin k) :=
  stemValue V i.val * (V (i,1) * V (i,2) * (V (i,3))⁻¹ * (V (i,4))⁻¹) *
    (stemValue V i.val)⁻¹

theorem realize_loops (H : Fin k → L) : ∃ V : Strip k → L, loops V = H := by
  let V : Strip k → L := fun (i,j) => if j = 1 then H i else 1
  have z (j : ℕ) : stemValue V j = 1 := by
    induction j with
    | zero => rfl
    | succ j h =>
      by_cases q : j < k <;> simp [stemValue,h,q,V]
  refine ⟨V,?_⟩
  funext i
  rw [loops,z]
  simp [V]

variable [TopologicalSpace L] [IsTopologicalGroup L]

theorem stemValue_cont (k j : ℕ) : Continuous (fun V : Strip k → L => stemValue V j) := by
  induction j with
  | zero => exact continuous_const
  | succ j h =>
    by_cases q : j < k
    · simp only [stemValue,dite_eq_left q]
      exact h.mul (continuous_apply _)
    · simpa only [stemValue,dite_eq_right q,mul_one] using h

def loopMap (k : ℕ) (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] :
    C(Strip k → L,Fin k → L) :=
  ⟨loops,continuous_pi fun i => by
    unfold loops
    have h := stemValue_cont (L := L) k i.val
    fun_prop⟩

end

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

def duration (k : ℕ) := 2*k+2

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
