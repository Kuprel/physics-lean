import CheckExcursions
import CheckAverage

/-!
# Exponential decay of adjoint averaging from an entire time slice

The expectation is under the actual blocked Wilson law at level m.
The decay factor is uniform in the finest cutoff, volume, duration
of the walk and choice of a bounded field on the slice.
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

open WilsonResampling YM.RG
attribute [local instance] prior_right

variable {A : History G} (h : A.Selected) (m : ℕ)

theorem prior_haar (G : Gauge) (c : Side) : (YM.Wilson.prior G c).IsHaarMeasure := by
  unfold YM.Wilson.prior
  infer_instance

attribute [local instance] prior_haar

def stripHaar (G : Gauge) (k : ℕ) : Measure (Strip k → G.El) :=
  Measure.pi fun _ => G.probHaar

local instance (G : Gauge) (k : ℕ) : (stripHaar G k).IsHaarMeasure := by
  unfold stripHaar
  infer_instance

local instance (G : Gauge) (k : ℕ) : IsProbabilityMeasure (stripHaar G k) := by
  unfold stripHaar
  infer_instance

theorem strip_cost (N p : ℕ) (v : m < N) {k : ℕ} (a : k < (A.S.side m p).val)
    (x : Site (A.S.side m p)) :
    LocalCost (law h N p m v) (range (strip a x)) (Fintype.card (Strip k) * bondCost A m) := by
  have e := local_cost h N p m v (Finset.univ.map (strip a x))
  rwa [Finset.card_map,Finset.card_univ,Finset.coe_map,Finset.coe_univ,image_univ] at e

theorem strip_eventually (A : History G) (m k : ℕ) :
    ∀ᶠ p in atTop, k < (A.S.side m p).val := by
  filter_upwards [A.S.period_strict.tendsto_atTop.eventually (eventually_gt_atTop k)] with p z
  exact z.trans_le (Nat.le_mul_of_pos_right _ (A.S.denominator m).property)

theorem cost_pos (A : History G) (m : ℕ) : 0 < bondCost A m := by
  have a := A.levels.fits.delayed (m+1)
  unfold bondCost
  exact mul_pos (by linarith) A.levels.clock.kernel.penalty_pos

/-- The drop applies to weights depending on all higher layers,
with the same constants across the entire family of lattices. -/
theorem strip_layers (s : G.Simple) :
    ∃ R : ℕ, 0 < R ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ᶠ p in atTop, ∀ (N : ℕ) (v : m < N),
        ∃ δ : Site (A.S.side m p) → C(Config G (A.S.side m p),ℝ),
          Nonempty (Layers (state h N p m v.le) height δ R η) ∧
          ∀ x U, Turns (colorWalk U) x R (δ x U) := by
  obtain ⟨k,_,F,⟨V,b⟩,q,t⟩ := strip_turns s
  let K := Fintype.card (Strip k) * bondCost A m
  have r := patchRate_range (stripHaar G k)
    (show 0 ≤ K from mul_nonneg (Nat.cast_nonneg _) (cost_pos A m).le) b q
  have d : 0 < duration k := by unfold duration; omega
  refine ⟨duration k,d,patchRate (stripHaar G k) K F,r.1,r.2,?_⟩
  filter_upwards [strip_eventually A m k] with p a
  intro N v
  have sep (x y : Site (A.S.side m p)) (w : height y + duration k ≤ height x) :=
    strip_disjoint a x y (by omega)
  refine ⟨fun x => onPatch (strip a x) F,⟨?_⟩,t _ a⟩
  exact patchLayers (YM.Wilson.prior G (A.S.side m p)) (stripHaar G k)
    (law_positive h N p m v) (state h N p m v.le) rfl (strip a) sep
    (strip_cost h m N p v a) F q

theorem adjoint_decay (s : G.Simple) :
    ∃ R : ℕ, 0 < R ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ p in atTop, ∀ (N : ℕ) (v : m < N),
        ∀ f : Site (A.S.side m p) → C(Config G (A.S.side m p),G.Color),
        (∀ x U, ‖f x U‖ ≤ 1) → (∀ x, 0 < height x → ∀ U, f x U = 0) →
        ∀ (n j : ℕ) (x : Site (A.S.side m p)), j*R ≤ height x →
          (state h N p m v.le).mean (fieldNorm f (smooth_color G _) n x) ≤ ρ ^ j := by
  obtain ⟨R,r,η,e,b,t⟩ := strip_layers h m s
  have u : (1/9:ℝ)^R < 1 := pow_lt_one₀ (by norm_num) (by norm_num) r.ne'
  have z : (1/9:ℝ)^R * η < 1 := (mul_le_of_le_one_right (by positivity) b).trans_lt u
  refine ⟨R,r,1-(1/9)^R*η,sub_pos.mpr z,sub_lt_self _ (by positivity),?_⟩
  filter_upwards [t] with p a
  intro N v f l q n j x d
  obtain ⟨δ,⟨L⟩,g⟩ := a N v
  have y := Layers.attenuation f (smooth_color G _) L (slow_height _) r le_rfl e b g l q n j x d
  rwa [factor,chance] at y

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.strip_cost
#print axioms WilsonPublicCheck.Blocking.strip_layers
#print axioms WilsonPublicCheck.Blocking.adjoint_decay
