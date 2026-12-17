import FromAxioms.OrderWindow
import FromAxioms.TimeVariation

/-!
# Vanishing of the equal-time flux for the commutator

Subtract the current for the exchanged word, pulling it back by the
same permutation in the real times. The scalar matrix entries cancel
on the equal-time hyperplane in the limit of zero central depth.
-/
namespace FromAxioms.OrderCut
open Function Filter Topology MeasureTheory
open SectionDecay (Times Tests q)
open TimeDecay (Bounded)
open TimeFlux (Current)
open TimeVariation (current slot)
open TimeSample (sample)
open ScalarTransfer (Model)
open SmearFourth (Weak)
noncomputable section
variable (c : OrderCut) {t y : ℝ} {ht : Weak t} (A : Model ht)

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

def difference (p : 0 < y) (F : Tests c.size) (δ : ℝ) : Current c.size :=
  let h := c.ordered p (pos_pos δ)
  (current A h F).sub ((current A h (F ∘ c.flip)).relabel c.flip)

theorem component (p : 0 < y) (F : Tests c.size) (δ : ℝ) (m : Fin c.size) (r : Times c.size) :
    (c.difference A p F δ).J m r =
      sample A (c.depths y (pos δ)) (slot m PlaneWard.X F) r -
      sample A (c.depths y (pos δ)) (slot m PlaneWard.X F ∘ c.flip) (r ∘ c.flip) := by
  simp only [difference,Current.sub,Current.relabel,current,c.slot_flip]

theorem sample_bound (p : 0 < y) (u : y ≤ 1) (F : Tests c.size) :
    ∃ B, 0 ≤ B ∧ ∀ δ, Bounded (sample A (c.depths y (pos δ)) F) B := by
  obtain ⟨d,B,h,a⟩ := c.growth A
  have q := TimeKernel.A_nonneg d h (show 0 ≤ (0:ℝ) from le_rfl) F
  refine ⟨TimeKernel.A d B 0 F / y^d,by positivity,fun δ r => ?_⟩
  have e := TimeKernel.centered (a (pos δ)) h r F p (u.trans one_le_two)
  rw [c.positive A (pos_pos δ) r p] at e
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact e

theorem difference_bound (p : 0 < y) (u : y ≤ 1) (F : Tests c.size) (m : Fin c.size) :
    ∃ B, 0 ≤ B ∧ ∀ δ, Bounded ((c.difference A p F δ).J m) B := by
  obtain ⟨B,b,a⟩ := c.sample_bound A p u (slot m PlaneWard.X F)
  obtain ⟨C,h,e⟩ := c.sample_bound A p u (slot m PlaneWard.X F ∘ c.flip)
  refine ⟨B+C,add_nonneg b h,fun δ r => ?_⟩
  rw [c.component]
  exact ((a δ).sub ((e δ).relabel c.flip)) r

theorem difference_limit (p : 0 < y) (F : Tests c.size) (m : Fin c.size)
    (r : Times c.size) (e : r c.i = r c.j) :
    Tendsto (fun δ => (c.difference A p F δ).J m r) (𝓝[>] 0) (𝓝 0) := by
  let G := slot m PlaneWard.X F
  have b : Continuous (fun δ => c.factor A r y δ (q r G) - c.factor A r y δ (q r G ∘ c.flip)) :=
    (c.continuous_gap A r p (q r G)).sub (c.continuous_gap A r p (q r G ∘ c.flip))
  have h := (b.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  rw [c.diagonal A e p (q r G),sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have a : 0 < δ := hδ
  rw [c.component,pos,if_pos a,sample,sample,← c.factorization A _ p a,← c.factorization A _ p a]
  change _ = c.factor A r y δ (q r G) - c.factor A (r ∘ c.flip) y δ (q r G ∘ c.flip)
  rw [c.fixed e]

theorem cancel (p : 0 < y) (u : y ≤ 1) (F : Tests c.size) :
    Tendsto (fun δ => ∫ r in c.region, (c.difference A p F δ).total r)
      (𝓝[>] 0) (𝓝 0) :=
  TimeOrder.cancel c.ne (c.difference_bound A p u F) (c.difference_limit A p F)

theorem flip_integral (f : Times c.size → ℂ) :
    (∫ r in c.region, f (r ∘ c.flip)) = ∫ r in c.window false, f r := by
  let e := TimeBlocks.permute c.flip
  have p : e ⁻¹' c.window false = c.region := Set.ext fun r => c.window_flip r
  rw [← p]
  exact (TimeBlocks.preserving c.flip).setIntegral_preimage_emb e.measurableEmbedding _ _

end
end FromAxioms.OrderCut
