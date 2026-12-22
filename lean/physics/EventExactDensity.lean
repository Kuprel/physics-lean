import physics.EventSaturatedSlope
import math.EventFiniteObstruction
import physics.EventFiniteHalo
import physics.EventFiniteNoise

/-!
# The sharp set of halo densities for a finite experiment

Hold the metric coefficients at the observed radii fixed.
At the target, the dominant energy inequality is the only
remaining restriction on the density. The lower endpoint is
included. Other sampled locations keep their original first jets.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics

variable {ι : Type*} [Fintype ι] (S : ι → Shot Halo.model)

theorem sharp {δ y : ℝ} (d : 0 < δ) (a : 77/1280 ≤ y) :
    ∃ V : Base, Clocks.Isolated V ∧ Fits S V ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
      (∀ i, V.D (sites S i) = Halo.factor.D (sites S i)) ∧
      radial V = 401/640 ∧ V.pressure 20 = Halo.factor.pressure 20 ∧ V.density 20 = y := by
  rcases le_total (81/1280) y with w|w
  · exact density S d w
  let z := (81/1280-y)*320
  have m : z ∈ Icc (0:ℝ) 1 := by unfold z; constructor <;> linarith
  let c := min (δ/4) (1/400)
  have p : 0 < c := by unfold c; positivity
  obtain ⟨f,u,v,g,t⟩ := Saturation.segment (rows Halo.factor S) (sites S) p m
  have b : c ≤ 1/400 := min_le_right _ _
  have h : Mild f := fun r => (neg_le_neg b).trans (abs_lt.mp (t r)).1.le
  have k : (halo h).D 20 = Halo.factor.D 20 := by
    simp [halo,altered,factorAt,v]
  obtain ⟨_,e,_⟩ := central h v
  refine ⟨halo h,g.isolated h,fits S h u,fun r => ?_,fun i => ?_,?_,?_,?_⟩
  · exact (close h p (b.trans (by norm_num)) t r).trans_le
      (by linarith only [show c ≤ δ/4 from min_le_left _ _])
  · by_cases l : sites S i = 20
    · rwa [l]
    exact ((fits S h u).2 i l).1
  · rw [radial,k]
    exact original.1
  · rw [Factor.pressure,k,Factor.pressure]
  rw [e,rho]
  unfold z
  ring

theorem full_range {δ : ℝ} (d : 0 < δ) (y : ℝ) :
    (∃ V : Base, Clocks.Isolated V ∧ Fits S V ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
      (∀ i, V.D (sites S i) = Halo.factor.D (sites S i)) ∧
      radial V = 401/640 ∧ V.density 20 = y) ↔ 77/1280 ≤ y := by
  constructor
  · rintro ⟨V,n,_,_,_,q,rfl⟩
    have k : V.D 20 = Halo.factor.D 20 := by
      refine mul_right_cancel₀ (show Halo.model.F (20^2) ≠ 0 by
        norm_num [Halo.model,Halo.f]) (q.trans original.1.symm)
    have t := (n.energy 20 (by norm_num [Halo.model])).2.1
    rw [Factor.pressure,k] at t
    norm_num [Halo.model,Halo.factor,Halo.d,Halo.e,Halo.f,Halo.a] at t
    exact t
  intro a
  obtain ⟨V,n,k,c,b,q,_,t⟩ := sharp S d a
  exact ⟨V,n,k,c,b,q,t⟩

end
end Theory.EventGeometry.Spherical.Radial.Perturb
