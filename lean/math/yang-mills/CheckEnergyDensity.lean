import CheckStressGap
import math.WilsonPolarization

/-!
# Only the reflected energy density is needed

Use the diagonal tensor on slightly tilted axes to control mixed
entries. The test on the Wilson mixture still requires a quantitative
large-time estimate.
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

def energy := E.tensor timeAxis timeAxis

def change (q : C.Token) (i j : Axis) (t s : ℝ) :=
  atPoint T (E.tensor i j) [(0,q)] (along (2*t)) -
    atPoint T (E.tensor i j) [(0,q)] (along (2*t+s))

theorem change_symmetric (q : C.Token) (i j : Axis) : E.change q i j = E.change q j i := by
  funext t s
  simp only [change,tensor,E.stress.symmetric i j]

theorem spin_back (R : Ward.Rotation) (q : C.Token) :
    E.spin R (E.spin R⁻¹ q) = E.token (T.project q) := by
  let A (S : Ward.Rotation) (d : T.Tag) : T.Tag := ⟨d.1,E.stress.act d.1 S d.2⟩
  have k (S : Ward.Rotation) (w : C.Token) : E.spin S w = E.token (A S (T.project w)) := rfl
  rw [k,k,E.token_eq]
  simp only [A,← E.stress.composition,mul_inv_cancel,E.stress.identity]

theorem energy_back (R : Ward.Rotation) : E.spin R (E.spin R⁻¹ E.energy) = E.energy := by
  rw [E.spin_back,energy,tensor,E.token_eq]

theorem origin_good (r : ℝ) (p : 0 < r) (q v : C.Token) :
    Good ([(along r,q),(0,v)] : Raw C) := by
  have h : along r ≠ 0 := by
    intro e
    have j := along_time r
    rw [e] at j
    exact p.ne (show (0:ℝ) = r from j)
  simp [Good,h]

theorem read_tilt (R : Ward.Rotation) (r : ℝ) (hr : 0 < r) (q : C.Token) :
    atPoint T E.energy [(0,E.spin R q)] (rot R (along r)) =
      ∑ i : Axis, ∑ j : Axis, ((R⁻¹).val i timeAxis * (R⁻¹).val j timeAxis) *
        atPoint T (E.tensor i j) [(0,q)] (along r) := by
  have k := origin_good r hr (E.spin R⁻¹ E.energy) q
  have j := E.turn_point R k
  rw [E.energy_back,turnWord,List.map_cons,List.map_nil,map_zero] at j
  rw [j]
  exact E.rotated_tensor R⁻¹ timeAxis timeAxis _ ((point_good _ _ _).mp k)

theorem change_probe (q : C.Token) {v : Spacetime} {R : Ward.Rotation}
    (h : rot R v = axis timeAxis) {t s : ℝ} (ht : 1 ≤ t) (hs : 0 ≤ s) :
    radial (E.change q) v t s =
      atPoint T E.energy [(0,E.spin R q)] (rot R (along (2*t))) -
      atPoint T E.energy [(0,E.spin R q)] (rot R (along (2*t+s))) := by
  rw [E.read_tilt R _ (by linarith),E.read_tilt R _ (by linarith)]
  simp only [radial,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,change,mul_sub,
    Finset.sum_sub_distrib,inverse_column h]

theorem tilted_time {v : Spacetime} {R : Ward.Rotation}
    (e : ∀ x, rot R x timeAxis = ⟪v,x⟫_ℝ) (r : ℝ) :
    time (rot R (along r)) = r * v timeAxis := by
  change rot R (along r) timeAxis = _
  rw [e,along_eq,inner_smul_right,dot_axis]

theorem change_tail (p : 0 < α) (h : E.Fast α E.energy) (q : C.Token) (i j : Axis) :
    E.change q i j ∈ tails α := by
  refine recover _ _ (E.change_symmetric q) timeAxis ?_ i j
  intro v hv b
  obtain ⟨R,hR,e⟩ := turn timeAxis hv
  obtain ⟨M,r,m⟩ := E.isolated p h (1/2) (by norm_num) [E.spin R q]
  have y : Behind 0 [(0,E.spin R q)] := by simp [Behind,time]
  refine ⟨M,r.le,?_⟩
  intro t s ht hs
  rw [E.change_probe q hR ht hs]
  apply m _ (placed_one _ _ _) 0 y t ht
  · rw [tilted_time e]
    nlinarith
  rw [tilted_time e]
  nlinarith

theorem axis_point (q : C.Token) {r : ℝ} (hr : 0 < r) :
    E.axisPair q r = atPoint T q [(0,E.lattice.starToken q)] (along r) := by
  have j := E.perm_read (origin_good r hr q (E.lattice.starToken q))
    (List.Perm.swap _ _ [])
  exact congrArg Complex.re j.symm

theorem energy_total (p : 0 < α) (h : E.Fast α E.energy) : E.StressTail (α/2) := by
  let g' (i j : Axis) := E.change (E.lattice.starToken (E.tensor i j)) i j
  have k : (∑ i, ∑ j, g' i j) ∈ tails α :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => E.change_tail p h _ _ _
  obtain ⟨A,r,m⟩ := tail_square k
  refine ⟨A,r,?_⟩
  intro t s ht hs
  have a := m t s ht hs
  simp only [Finset.sum_apply,g',change,Finset.sum_sub_distrib] at a
  simpa only [total,E.axis_point _ (by linarith : 0 < 2*t),
    E.axis_point _ (by linarith : 0 < 2*t+s)] using a

theorem energy_gap (p : 0 < α) (h : E.Fast α E.energy) :
    Disjoint (operatorEnergies T) (Ioo 0 (α/8000000)) := by
  rw [show α/8000000 = α/2/4000000 by ring]
  exact E.stress_gap (half_pos p) (E.energy_total p h)

end EuclideanData

end Reflected

theorem matched_of_energy
    (w : ∀ G, ∃ M : MatchedModel G, ∃ α : ℝ, 0 < α ∧ M.data.Fast α M.data.energy) :
    UnsolvedTargets.yangMillsGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,α,p,h⟩ := w G
  exact ⟨M,α/8000000,by positivity,M.data.energy_gap p h⟩

theorem stress_iff_energy {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) :
    (∃ α : ℝ, 0 < α ∧ M.data.StressTail α) ↔
      ∃ α : ℝ, 0 < α ∧ M.data.Fast α M.data.energy := by
  constructor
  · rintro ⟨α,p,h⟩
    exact ⟨α,p,M.data.tensor_fast h _ _⟩
  rintro ⟨α,p,h⟩
  exact ⟨α/2,half_pos p,M.data.energy_total p h⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.energy_total
#print axioms WilsonPublicCheck.Reflected.EuclideanData.energy_gap
#print axioms WilsonPublicCheck.matched_of_energy
#print axioms WilsonPublicCheck.stress_iff_energy
