import math.MaxwellCurlFrame

/-!
# The Maxwell evolution operator in energy coordinates

The diagonal term differentiates the conversion back to fluxes in time.
The off-diagonal zeroth-order term differentiates the conversion to
spatial one-forms in space.
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

def join3 (x y : Triplet) : Sextet := Sum.elim x y

namespace Frame
variable (F : Frame)

def lower (p : Event) : Six → Six → ℝ
  | inl i, inl j => -F.H p i j
  | inr i, inr j => -F.H p i j
  | inl i, inr j => F.R p i j
  | inr i, inl j => -F.R p i j

def operator : Coeff Six where
  entry
    | none, i, j => fun p => F.lower p i j
    | some k, i, j => fun p => principal (F.Z p) k i j
  symm k i j := funext fun p => symmetric (F.Z p) k i j

def forcing (j : Triplet) : Sextet := join3 (-(apply3 F.Z j)) 0

def cone : Speed := fun p => speed (F.Z p) (F.W p)

theorem causal (p) : CausalAt F.operator F.cone p :=
  fun v ξ => principal_bound (F.inv p) v ξ

theorem scaling : HomogeneousSpeed F.cone :=
  fun _ _ h _ => speed_scale _ _ h _

theorem smooth_block (k i j : Index) : ContDiff ℝ ∞ (fun p => block (F.Z p) k i j) := by
  simp only [block,triple_product_permutation (F.Z _ i),unit,
    single_dotProduct,one_mul,cross_at]
  exact ((F.z j _).mul (F.z i _)).sub ((F.z j _).mul (F.z i _))

theorem smooth_operator : Smooth F.operator := by
  rintro (_|k) (i|i) (j|j)
  · exact (F.smooth_H i j).neg
  · exact F.smooth_R i j
  · exact (F.smooth_R i j).neg
  · exact (F.smooth_H i j).neg
  · exact contDiff_const
  · exact F.smooth_block k i j
  · exact (F.smooth_block k i j).neg
  · exact contDiff_const

theorem smooth_forcing {j : Triplet} (hj : Regular j) :
    ∀ i, ContDiff ℝ ∞ (F.forcing j i) := by
  rintro (i|i)
  · exact (smooth_apply3 F.z hj i).neg
  · exact contDiff_const

theorem left_block (x y : Triplet) (p) (i : Index) :
    Hyperbolic.spatial F.operator (join3 x y) (inl i) p =
    -(F.H p *ᵥ eval3 x p) i + F.crossTerm y p i := by
  simp only [Hyperbolic.spatial,action,operator,join3,Finset.sum_apply,
    Fintype.sum_option,Fintype.sum_sum_type,first,Pi.mul_apply,principal,lower,
    elim_inl,elim_inr,crossTerm,eval3,diff,mulVec,dotProduct,of_apply,neg_mul,
    Finset.sum_neg_distrib,zero_mul,Finset.sum_const_zero,zero_add,Pi.add_apply]
  ring

theorem right_block (x y : Triplet) (p) (i : Index) :
    Hyperbolic.spatial F.operator (join3 x y) (inr i) p =
    -(F.H p *ᵥ eval3 y p) i - F.crossTerm x p i := by
  simp only [Hyperbolic.spatial,action,operator,join3,Finset.sum_apply,
    Fintype.sum_option,Fintype.sum_sum_type,first,Pi.mul_apply,principal,lower,
    elim_inl,elim_inr,crossTerm,eval3,diff,mulVec,dotProduct,of_apply,neg_mul,
    Finset.sum_neg_distrib,zero_mul,Finset.sum_const_zero,add_zero,Pi.add_apply]
  ring

end Frame

/-- D and B denote electric and magnetic flux densities, respectively.
G D and G B are the corresponding spatial covectors. -/
def EvolutionAt (F : Frame) (j D B : Triplet) (p : Event) :=
  eval3 (diff T D) p = eval3 (rot (apply3 F.G B)) p - eval3 j p ∧
  eval3 (diff T B) p = -eval3 (rot (apply3 F.G D)) p

namespace Frame
variable (F : Frame)

theorem system_iff (x y j : Triplet) (p) :
    EvolvesAt F.operator (F.forcing j) (join3 x y) p ↔
      F.H p *ᵥ eval3 x p + eval3 (diff T x) p =
        F.crossTerm y p - F.Z p *ᵥ eval3 j p ∧
      F.H p *ᵥ eval3 y p + eval3 (diff T y) p = -F.crossTerm x p := by
  have src (i) : F.forcing j (inl i) p = -(F.Z p *ᵥ eval3 j p) i := by
    rw [← eval_apply3]; rfl
  have mag (i) : F.forcing j (inr i) p = 0 := rfl
  constructor
  · intro h
    constructor <;> ext i
    · have e := h (inl i)
      rw [F.left_block,src] at e
      change dir T (x i) p = _ at e
      simp only [Pi.add_apply,Pi.sub_apply,eval3,diff]
      rw [e]
      abel
    · have e := h (inr i)
      rw [F.right_block,mag] at e
      change dir T (y i) p = _ at e
      simp only [Pi.add_apply,Pi.neg_apply,eval3,diff]
      rw [e]
      abel
  rintro ⟨l,r⟩ (i|i)
  · rw [F.left_block,src]
    change dir T (x i) p = _
    have e := congrFun l i
    simp only [Pi.add_apply,Pi.sub_apply,eval3,diff] at e ⊢
    linarith only [e]
  rw [F.right_block,mag]
  change dir T (y i) p = _
  have e := congrFun r i
  simp only [Pi.add_apply,Pi.neg_apply,eval3,diff] at e ⊢
  linarith only [e]

theorem evolution_iff {D B : Triplet} (hd : Regular D) (hb : Regular B)
    (j : Triplet) (p) :
    EvolutionAt F j D B p ↔ EvolvesAt F.operator (F.forcing j)
      (join3 (apply3 F.Z D) (apply3 F.Z B)) p := by
  have e {u : Triplet} (hu : Regular u) :
      F.Z p *ᵥ eval3 (diff T u) p =
        F.H p *ᵥ eval3 (apply3 F.Z u) p + eval3 (diff T (apply3 F.Z u)) p := by
    simpa only [F.pull,H] using F.temporal (smooth_apply3 F.z hu) p
  rw [EvolutionAt,← F.multiply_iff p,← F.multiply_iff p (x:=eval3 (diff T B) p),
    e hd,e hb,mulVec_sub,mulVec_neg,F.constitutive,F.constitutive D,
    F.spatial (smooth_apply3 F.z hb),F.spatial (smooth_apply3 F.z hd),F.system_iff]

end Frame

end
end Theory.CurvedMaxwell
