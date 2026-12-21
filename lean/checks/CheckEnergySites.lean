import checks.CheckSparseSites
import checks.CheckSlabScales
import math.EnergyStationary

/-!
# Euclidean energy insertions at arbitrary spatial sites

Embed the entire three-dimensional space, including signed
combinations, into the positive time half-space. The quartic
rotation law identifies the separated values with one lateral
profile of the time-time component.
-/
namespace WilsonPublicCheck.Energy
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open RadialEnergy Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

open Sparse WilsonForms
def upper (u : Point) : above timeAxis :=
  ⟨site u.2 u.1.val,by
    change 0 < time (site u.2 u.1.val)
    rw [site_time]
    exact u.1.property⟩

def delta (u v : Point) := WilsonLaplace.mirror timeAxis (upper u).val + (upper v).val

theorem delta_time (u v : Point) : delta u v timeAxis = u.1.val + v.1.val := by
  change ((2 * time (site u.2 u.1.val)) • axis timeAxis - site u.2 u.1.val +
    site v.2 v.1.val) timeAxis = _
  rw [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    show axis timeAxis timeAxis = 1 by simp [axis]]
  change 2*time (site u.2 u.1.val)*1-time (site u.2 u.1.val)+time (site v.2 v.1.val) = _
  rw [site_time,site_time]
  ring

theorem delta_space (u v : Point) (j : Fin 3) :
    delta u v j.castSucc = (v.2-u.2) j := by
  have g : axis timeAxis j.castSucc = 0 := by fin_cases j <;> simp [axis,timeAxis]
  change ((2 * time (site u.2 u.1.val)) • axis timeAxis - site u.2 u.1.val +
    site v.2 v.1.val) j.castSucc = _
  rw [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,g,mul_zero,zero_sub]
  simp [site,sub_eq_neg_add]

theorem delta_norm (u v : Point) :
    ‖delta u v‖^2 = (u.1.val+v.1.val)^2 + ‖v.2-u.2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_castSucc,add_comm]
  simp only [delta_space,show delta u v (Fin.last 3) = _ from delta_time u v,
    Real.norm_eq_abs,sq_abs]

def lateral (t r : ℝ) := M.data.density (Quartic.point timeAxis 0 t r)

theorem delta_value (u v : Point) :
    M.data.density (delta u v) = orbit (lateral M) 0 u v := by
  have b : (0:Axis) ∈ side timeAxis := by decide
  have p : 0 < u.1.val+v.1.val := add_pos u.1.property v.1.property
  let x := Quartic.point timeAxis 0 (u.1.val+v.1.val) ‖v.2-u.2‖
  have e : x timeAxis = u.1.val + v.1.val := Quartic.point_time b _ _
  have nz : x ≠ 0 := by
    intro k
    rw [k] at e
    exact p.ne e
  rw [RadialEnergy.orbit,zero_add]
  apply Quartic.same M.covariant_density nz
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((Quartic.point_norm b _ _).trans (delta_norm u v).symm)
  exact e.trans (delta_time u v).symm

theorem lateral_positive (v : WilsonForms.Combo Point) :
    0 ≤ pair (orbit (lateral M) 0) v v := by
  have h := M.data.density_positive (v.map upper)
  rw [LaplaceTests.pull_pair] at h
  rw [show RadialEnergy.orbit (lateral M) 0 = (fun u v => M.data.density (delta u v)) from
    funext fun u => funext fun w => (delta_value M u w).symm]
  exact h

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.upper
#print axioms WilsonPublicCheck.Energy.delta
#print axioms WilsonPublicCheck.Energy.delta_time
#print axioms WilsonPublicCheck.Energy.delta_space
#print axioms WilsonPublicCheck.Energy.delta_norm
#print axioms WilsonPublicCheck.Energy.lateral
#print axioms WilsonPublicCheck.Energy.delta_value
#print axioms WilsonPublicCheck.Energy.lateral_positive
