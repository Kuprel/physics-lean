import math.EventHaloFreedom

/-!
# Three different limits on finite radial measurements

In the halo example even exact image data leave an open interval
for the radial coefficient under dominant energy. Without energy
control it can be made arbitrarily small. At the original value
of the metric the scaled Einstein density has no upper bound.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics

def param (h : ℝ) := √((401/640)/h)-1

theorem invert {h : ℝ} (p : 0 < h) : H (param h) = h := by
  rw [H,param,add_sub_cancel,sq_sqrt (by positivity)]
  field_simp

theorem local_range {η : ℝ} (e : 0 < η) :
    ∀ᶠ h in 𝓝 (401/640 : ℝ), 0 < h ∧ |param h| < η := by
  have w : ContinuousAt (fun h => |param h|) (401/640 : ℝ) := by
    unfold param
    fun_prop (disch := norm_num)
  have q : |param (401/640)| = 0 := by norm_num [param]
  exact (eventually_gt_nhds (by norm_num : (0:ℝ) < 401/640)).and
    (w.tendsto.eventually_lt_const (q.trans_lt e))

variable {ι : Type*} [Fintype ι] (S : ι → Shot Halo.model)

theorem interval {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ h in 𝓝 (401/640 : ℝ), ∃ V : Base,
      Clocks.Isolated V ∧ Fits S V ∧ radial V = h ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) := by
  obtain ⟨η,e,v⟩ := family S d
  filter_upwards [local_range e] with h p
  obtain ⟨V,n,a,b,c,_⟩ := v _ p.2 _ le_rfl
  exact ⟨V,n,a,c.trans (invert p.1),b⟩

theorem unrestricted {h : ℝ} (p : 0 < h) (w : h ≤ 401/640) :
    ∃ V : Base, Clocks.FiniteMass V ∧ (∀ F, V.small F) ∧ Fits S V ∧ radial V = h := by
  have a : 0 ≤ param h := sub_nonneg.mpr
    (one_le_sqrt.mpr (show (1:ℝ) ≤ (401/640)/h by rwa [le_div_iff₀ p,one_mul]))
  obtain ⟨f,y,u,b⟩ := raise 20 (rows Halo.factor S) (sites S) a (by norm_num : (0:ℝ) < 1/400)
  have k : Mild f := fun r => (b r).1.le
  exact ⟨halo k,finiteness k,small k,fits _ k y,(central k u).1.trans (invert p)⟩

theorem density {δ y : ℝ} (d : 0 < δ) (a : 81/1280 ≤ y) :
    ∃ V : Base, Clocks.Isolated V ∧ Fits S V ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
      (∀ i, V.D (sites S i) = Halo.factor.D (sites S i)) ∧
      radial V = 401/640 ∧ V.pressure 20 = Halo.factor.pressure 20 ∧ V.density 20 = y := by
  obtain ⟨η,p,v⟩ := family S d
  have m := div_nonneg (sub_nonneg.mpr a) (by norm_num : (0:ℝ) ≤ 401/16)
  obtain ⟨V,n,b,c,g,t,z⟩ := v 0 (by rwa [abs_zero]) _ m
  have q : radial V = 401/640 := by norm_num [g,H]
  have k : V.D 20 = Halo.factor.D 20 := by
    refine mul_right_cancel₀ (show Halo.model.F (20^2) ≠ 0 by
      norm_num [Halo.model,Halo.f]) (q.trans original.1.symm)
  refine ⟨V,n,b,c,fun i => ?_,q,?_,?_⟩
  · by_cases h : sites S i = 20
    · rwa [h]
    exact (b.2 i h).1
  · rw [Factor.pressure,k,Factor.pressure]
  rw [t,rho]
  ring

end
end Theory.EventGeometry.Spherical.Radial.Perturb
