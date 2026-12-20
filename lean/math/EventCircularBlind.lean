import math.EventDensityBoundary
import math.EventRadialRealization
import math.EventFullReadout

/-!
# All circular probe histories can miss the density

At finitely many sampled radii allow the entire probability history
of the circular Jacobi probe in any initial orientation. The density
range from the finite light experiment remains sharp.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open JacobiEvolution Coupled Orbital Spherical Spherical.Radial Spherical.Optics
open Spherical.Radial.Perturb

def Indistinguishable {G : Exterior} (U V : Factor G) (F : Flash G) :=
  ∀ (h : U.small F) (k : V.small F) (Q : Mat) (t : ℝ),
    Full.sample ((U.site F h).experiment Q) t =
      Full.sample ((V.site F k).experiment Q) t

theorem circular {G : Exterior} {U V : Factor G} {F : Flash G}
    (e : U.D F.o = V.D F.o) : Indistinguishable U V F := by
  intro h k Q t
  have r : U.site F h = V.site F k := by
    unfold Factor.site
    congr
  rw [r]

variable {ι : Type*} [Fintype ι] (S : ι → Shot Halo.model)

theorem all_times {δ y : ℝ} (d : 0 < δ) (a : 77/1280 ≤ y) :
    ∃ V : Base, Clocks.Isolated V ∧ Fits S V ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
      (∀ i, Indistinguishable V Halo.factor (S i).flash) ∧
      Indistinguishable V Halo.factor Halo.pulse ∧
      radial V = 401/640 ∧ V.pressure 20 = Halo.factor.pressure 20 ∧ V.density 20 = y := by
  obtain ⟨V,h,g,c,e,v,p,r⟩ := sharp S d a
  have b : V.D 20 = Halo.factor.D 20 := by
    exact mul_right_cancel₀ (show Halo.model.F (20^2) ≠ 0 by
      norm_num [Halo.model,Halo.f]) (v.trans original.1.symm)
  exact ⟨V,h,g,c,fun i => circular (e i),circular b,v,p,r⟩

end
end Theory.EventGeometry.Crossing
