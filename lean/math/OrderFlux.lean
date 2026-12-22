import math.OrderWindow
import math.TimeVariation

/-!
# Vanishing of the equal-time flux for the commutator

Subtract the current for the exchanged word, pulling it back by the
same permutation in the real times. The scalar matrix entries cancel
on the equal-time hyperplane in the limit of zero central depth.
-/
namespace Theory.OrderCut
open Function Filter Topology MeasureTheory
open SectionDecay (Times Tests q)
open TimeDecay (Bounded)
open TimeFlux (Current)
open TimeVariation (slot)

noncomputable section
variable (c : OrderCut) {t y : ℝ}

theorem fixed {r : Times c.size} (e : r c.i = r c.j) : r ∘ c.flip = r := by
  funext a
  by_cases u : a = c.i
  · subst a; rw [comp_apply,flip_i,e]
  by_cases v : a = c.j
  · subst a; rw [comp_apply,flip_j,e]
  rw [comp_apply,flip,Equiv.swap_apply_of_ne_of_ne u v]

theorem slot_flip (m : Fin c.size) (F : Tests c.size) :
    slot (c.flip.symm m) PlaneWard.X (F ∘ c.flip) = slot m PlaneWard.X F ∘ c.flip := by
  rw [slot,slot,Function.update_comp_equiv,comp_apply,Equiv.apply_symm_apply]

def pos (δ : ℝ) := if 0 < δ then δ else 1
theorem pos_pos (δ : ℝ) : 0 < pos δ := by unfold pos; split_ifs <;> first | assumption | norm_num

theorem flip_integral (f : Times c.size → ℂ) :
    (∫ r in c.region, f (r ∘ c.flip)) = ∫ r in c.window false, f r := by
  let e := TimeBlocks.permute c.flip
  have p : e ⁻¹' c.window false = c.region := Set.ext fun r => c.window_flip r
  rw [← p]
  exact (TimeBlocks.preserving c.flip).setIntegral_preimage_emb e.measurableEmbedding _ _

end
end Theory.OrderCut
