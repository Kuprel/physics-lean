import CheckEnergyDensity
import math.WilsonSpin
import math.WilsonPower

/-!
# Reflection positivity for the local time-time component
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonAxes WilsonTime
variable {c h α : ℝ} {u w : Raw C} {v : List C.Token}

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

open WilsonLaplace
open scoped ContDiff
variable {x : Spacetime} {r : ℝ}

def two (q v : C.Token) (x : Spacetime) := atPoint T q [(0,v)] x

def density (x : Spacetime) := two (T:=T) E.energy E.energy x

theorem adjoint_energy :
    WilsonData.physicalLabel T (E.lattice.starToken E.energy) =
      WilsonData.physicalLabel T E.energy := by
  rw [E.continuum.adjoints.respects]
  obtain ⟨ph⟩ := E.continuum.vacuumSectors
  have d := ph.source T.selected
  have v := d.stressAdjoint timeAxis timeAxis
  rw [d.commonAdjoint] at v
  suffices WilsonData.physicalLabel T E.energy = Reconstruction.minkowskiStress T timeAxis timeAxis by
    rwa [this]
  rw [WilsonData.physicalLabel,energy,tensor,E.token_eq]
  simp [Reconstruction.minkowskiStress,Reconstruction.wickAxis]

theorem away_good (p : x ≠ 0) (q v : C.Token) :
    Good ([(x,q),(0,v)] : Raw C) := by simp [Good,p]

theorem nonzero_above (p : x ∈ above timeAxis) : x ≠ 0 := by
  intro e
  subst x
  exact lt_irrefl (0:ℝ) p

theorem adjoint_two (p : x ≠ 0) :
    two (T:=T) E.energy (E.lattice.starToken E.energy) x = E.density x := by
  have e := away_good p E.energy E.energy
  have j := E.perm_read e (List.Perm.swap _ _ [])
  have a := E.perm_read (away_good p E.energy (E.lattice.starToken E.energy))
    (List.Perm.swap _ _ [])
  obtain ⟨L,l⟩ := moment_first E.continuum.fieldSpace
    ((point_good _ _ _).mp (show Good [(0,E.energy),(x,E.energy)] from by simp [Good,p.symm]))
    (marks T [(x,E.energy)])
  simp only [two,density,atPoint,a,j,read_cons,l]
  exact congrArg (fun u => (L u).re) E.adjoint_energy

theorem density_axis (p : 0 < r) :
    WilsonLaplace.value timeAxis E.density r = E.axisPair E.energy r := by
  have b : along r ≠ 0 := by
    rw [along_eq]
    exact nonzero_above (spine_above timeAxis p)
  rw [E.axis_point _ p,show atPoint T E.energy [(0,E.lattice.starToken E.energy)] (along r) =
    E.density (along r) from E.adjoint_two b,along_eq]
  rfl

theorem mirror_flip (x : Spacetime) : WilsonLaplace.mirror timeAxis x = -flip x := by
  have u := flip_diff x
  rw [along_eq] at u
  change (2*time x) • axis timeAxis - x = _
  rw [← u]
  abel

theorem single_base (x y : above timeAxis) :
    E.base (single E.energy (x:=x.val) x.property) (single E.energy (x:=y.val) y.property) =
      E.density (WilsonLaplace.mirror timeAxis x.val + y.val) := by
  have b := nonzero_above (above_add x y)
  have j := E.perm_read (away_good b E.energy (E.lattice.starToken E.energy))
    (List.Perm.swap _ _ [])
  rw [← E.adjoint_two b,two,atPoint,j,mirror_flip,add_comm]
  have w := disjoint_halves E.lattice (single E.energy (x:=x.val) x.property).property
    (single E.energy (x:=y.val) y.property).property
  change Good [(flip x.val,E.lattice.starToken E.energy),(y.val,E.energy)] at w
  change (read T none [(flip x.val,E.lattice.starToken E.energy),(y.val,E.energy)]).re = _
  rw [← stationary E.lattice E.readings _ w (-flip x.val)]
  simp only [move,List.map_cons,List.map_nil,add_neg_cancel]

theorem density_positive : PositiveTime timeAxis E.density := by
  have z : WilsonJet.Positive E.base := E.base_pos
  have u := z.pull (fun x : above timeAxis => atom (single E.energy (x:=x.val) x.property))
  simpa only [atom_pair,single_base] using! u

theorem density_anti : AntitoneOn (WilsonLaplace.value timeAxis E.density) (Ioi 0) := by
  intro u p v q a
  rw [E.density_axis p,E.density_axis q]
  exact E.axis_anti _ p q a

end EuclideanData

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.adjoint_energy
#print axioms WilsonPublicCheck.Reflected.EuclideanData.density_positive
#print axioms WilsonPublicCheck.Reflected.EuclideanData.density_axis
