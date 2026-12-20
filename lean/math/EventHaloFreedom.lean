import math.EventAlteredHalo
import math.EventHiddenJets
import math.EventImageRows

/-!
# The finite data admit an interval of radial coefficients

At the same time, even with a fixed radial coefficient, they
admit arbitrarily large local Einstein density. The first
jets at all other sampled radii can be held fixed.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics

abbrev Base := Factor Halo.model

def radial (V : Base) := V.D 20 * Halo.model.F (20^2)
def H (x : ℝ) := (401/640)/(1+x)^2
def rho (x A : ℝ) := 1 - (1199/1280)/(1+x)^2 + (401/16)*A/(1+x)^3

theorem original :
    radial Halo.factor = 401/640 ∧ Halo.factor.density 20 = 81/1280 := by
  norm_num [radial,Factor.density,Factor.pressure,Halo.factor,Halo.model,
    Halo.d,Halo.e,Halo.f,Halo.a]

theorem central {f : jets 20} (h : Mild f) {x A : ℝ} (u : f.val 20 = (x,A)) :
    radial (halo h) = H x ∧ (halo h).density 20 = rho x A ∧
      (halo h).pressure 20 = 3/2*H x-1 := by
  norm_num [radial,Factor.density,Factor.pressure,halo,altered,factorAt,u,
    Halo.factor,Halo.model,Halo.d,Halo.e,Halo.f,Halo.a,H,rho]
  split_ands <;> ring

variable {ι : Type*} (S : ι → Shot Halo.model)

def FixedOff (V : Base) := ∀ i, sites S i ≠ 20 →
  V.D (sites S i) = Halo.factor.D (sites S i) ∧ V.E (sites S i) = Halo.factor.E (sites S i)

def Fits (V : Base) := MatchAll Halo.factor S V ∧ FixedOff S V

theorem fits {f : jets 20} (h : Mild f)
    (a : Silent (rows Halo.factor S) (sites S) f) : Fits S (halo h) :=
  ⟨all_images _ _ h.good a,unchanged_sites _ _ h.good a⟩

variable [Fintype ι]

theorem family {δ : ℝ} (d : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, |x| < η → ∀ A : ℝ, 0 ≤ A →
      ∃ V : Base, Clocks.Isolated V ∧ Fits S V ∧
        (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
        radial V = H x ∧ V.density 20 = rho x A ∧ V.pressure 20 = 3/2*H x-1 := by
  let c := min (δ/4) (1/400)
  have a : 0 < c := by unfold c; positivity
  obtain ⟨η,y,q⟩ := joint 20 (rows Halo.factor S) (sites S) a (by norm_num : (0:ℝ) < 1/10000)
  refine ⟨η,y,fun x b A p => ?_⟩
  obtain ⟨f,u,z,h⟩ := q x b A p
  have t : c ≤ 1/400 := min_le_right _ _
  have k : Mild f := fun r => (neg_le_neg t).trans (abs_lt.mp (h r).1).1.le
  refine ⟨halo k,isolated k (fun r => (h r).2.le),fits _ k u,fun r => ?_,central k z⟩
  exact (close k a (t.trans (by norm_num)) (fun r => (h r).1) r).trans_le
    (by linarith only [show c ≤ δ/4 from min_le_left _ _])

end
end Theory.EventGeometry.Spherical.Radial.Perturb
