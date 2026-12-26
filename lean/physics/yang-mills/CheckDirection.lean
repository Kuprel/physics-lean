import CheckHalf
import math.WilsonAxes

/-!
# Comparing insertions in different spatial locations from a time-axis test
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

def spin (R : Ward.Rotation) (q : C.Token) : C.Token :=
  E.token ⟨(T.project q).1,E.stress.act (T.project q).1 R (T.project q).2⟩

def turnWord (R : Ward.Rotation) (w : Raw C) : Raw C :=
  w.map fun p => (rot R p.1,E.spin R p.2)

theorem turn_append (R : Ward.Rotation) (u w : Raw C) :
    E.turnWord R (u++w) = E.turnWord R u ++ E.turnWord R w := List.map_append

theorem turn_move (R : Ward.Rotation) (x : Spacetime) (w : Raw C) :
    E.turnWord R (move x w) = move (rot R x) (E.turnWord R w) := by
  simp only [turnWord,move,List.map_map,comp_def,map_add]

theorem turn_spread (R : Ward.Rotation) (a : Spread c w) : Spread c (E.turnWord R w) := by
  simpa only [Spread,turnWord,List.pairwise_map,rot_dist] using a

theorem turn_placed (R : Ward.Rotation) (a : Placed c v w) :
    Placed c (v.map (E.spin R)) (E.turnWord R w) := by
  refine ⟨?_,E.turn_spread R a.spread⟩
  simp only [← a.labels,turnWord,List.map_map,comp_def]

theorem turn_read (R : Ward.Rotation) (a : Good w) :
    read T none (E.turnWord R w) = read T none w := by
  rw [← List.ofFn_get w] at a ⊢
  rw [Good,List.map_ofFn,List.nodup_ofFn] at a
  simp only [turnWord,List.map_ofFn,comp_def,read_ofFn,spin,token_eq]
  exact E.stress.covariance none w.length (fun i => T.project (w.get i).2)
    (WithLp.toLp 2 fun i => (w.get i).1) a R

theorem turn_point (R : Ward.Rotation) {q : C.Token} {x : Spacetime} (a : Good ((x,q)::w)) :
    atPoint T (E.spin R q) (E.turnWord R w) (rot R x) = atPoint T q w x :=
  congrArg Complex.re (E.turn_read R a)

theorem along_eq (s : ℝ) : along s = s • axis timeAxis := (axis_multiple _ _).symm

include E

/-- A fixed spatial offset has vanishing effect at large positive
time. The two rays are compared along the time direction of a
third coordinate frame. No quantitative decay is used here. -/
theorem lateral (q : C.Token) (hc : 0 < c) (a : Spread c w) (x y : Spacetime) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto (fun r : ℝ => atPoint T q w (x + along r) -
        atPoint T q w (y + along (r+d))) atTop (𝓝 0) := by
  obtain ⟨R,d,s,dp,sp,p,b⟩ := transversal timeAxis x y
  have k : Tendsto (fun r => time (rot R (x + along r))) atTop atTop := by
    simp only [along_eq]
    exact recession R timeAxis x p
  refine ⟨d,dp,(E.late (E.spin R q) hc (E.turn_spread R a) k sp).congr' ?_⟩
  obtain ⟨h,i⟩ := Behind.exists_plane w
  filter_upwards [eventually_gt_atTop (h-time x),eventually_gt_atTop (h-time y)] with r hr u
  have l := i.clear (a.good hc) (show h < time (x + along r) by rw [shift_time]; linarith) q
  have m := i.clear (a.good hc) (show h < time (y + along (r+d)) by rw [shift_time]; linarith) q
  have z : rot R (y + along (r+d)) = rot R (x + along r) + along s := by
    simp only [along_eq,b]
  rw [← z,E.turn_point R l,E.turn_point R m]


theorem laterally_uniform {q : C.Token} (p : 0 < α) (f : E.Fast α q)
    (hc : 0 < c) (v : List C.Token) :
    ∃ K : ℝ, 0 < K ∧ ∀ w, Placed c v w → Behind (-c) w →
      ∀ (t : ℝ), 1 ≤ t → ∀ x y : Spacetime, t ≤ time x → t ≤ time y →
        |atPoint T q w x - atPoint T q w y| ≤ K * Real.exp (-α*t) := by
  obtain ⟨K,hK,b⟩ := E.parallel_bound f hc v
  refine ⟨2*K,by positivity,?_⟩
  intro w a i t ht x y l m
  obtain ⟨d,h,e⟩ := E.lateral q hc a.spread x y
  have k (z : Spacetime) (hz : t ≤ time z) (r : ℝ) (hr : 0 ≤ r) :
      |atPoint T q w z - atPoint T q w (z + along r)| ≤ K * Real.exp (-α*t) :=
    (b w a i z (ht.trans hz) r hr).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr p.le))) hK.le)
  have j := (tendsto_const_nhds (x:=2*K*Real.exp (-α*t))).add e.abs
  rw [abs_zero,add_zero] at j
  apply ge_of_tendsto j
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have u := k x l r hr
  have z := k y m (r+d) (add_nonneg hr h)
  have j := abs_le.mp (le_refl |atPoint T q w (x+along r) - atPoint T q w (y+along (r+d))|)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp u).1,(abs_le.mp z).2],
    by linarith [(abs_le.mp u).2,(abs_le.mp z).1]⟩

/-- Control the oscillation of an insertion anywhere beyond a
parallel plane. Only the list of spectator fields and their minimum
separation affect the prefactor. -/
def Isolated {T : Hierarchy C} (α : ℝ) (q : C.Token) : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ v : List C.Token,
    ∃ K : ℝ, 0 < K ∧ ∀ (w : Raw C), Placed c v w →
      ∀ h, Behind h w → ∀ t, 1 ≤ t → ∀ x y : Spacetime,
        h + c + t ≤ time x → h + c + t ≤ time y →
        |atPoint T q w x - atPoint T q w y| ≤ K * Real.exp (-α*t)

theorem isolated {q : C.Token} (p : 0 < α) (f : E.Fast α q) : Isolated (T:=T) α q := by
  intro c hc v
  obtain ⟨K,b,k⟩ := E.laterally_uniform p f hc v
  refine ⟨K,b,?_⟩
  intro w a h i t ht x y l m
  let d := -c-h
  have j := k _ (a.shifted d) ((i.shifted d).mono (by dsimp [d]; linarith)) t ht
    (x + along d) (y + along d) (by rw [shift_time]; dsimp [d]; linarith)
      (by rw [shift_time]; dsimp [d]; linarith)
  have z := a.spread.good hc
  rwa [E.point_shift _ (i.clear z (by linarith : h < time x) q),
    E.point_shift _ (i.clear z (by linarith : h < time y) q)] at j



/-- A separating hyperplane can have any fixed unit normal.
Only the rotated single field has to satisfy the isolation test. -/
theorem normal {q : C.Token} {n : Spacetime} (hn : ‖n‖ = 1)
    (f : ∀ R, Isolated (T:=T) α (E.spin R q)) (hc : 0 < c) (v : List C.Token) :
    ∃ K : ℝ, 0 < K ∧ ∀ w, Placed c v w → ∀ h, (∀ z ∈ w, ⟪n,z.1⟫_ℝ ≤ h) →
      ∀ t, 1 ≤ t → ∀ x y : Spacetime,
        h+c+t ≤ ⟪n,x⟫_ℝ → h+c+t ≤ ⟪n,y⟫_ℝ →
        |atPoint T q w x - atPoint T q w y| ≤ K * Real.exp (-α*t) := by
  obtain ⟨R,_,e⟩ := turn timeAxis hn
  have a (x : Spacetime) : time (rot R x) = ⟪n,x⟫_ℝ := e x
  obtain ⟨K,hk,b⟩ := f R c hc (v.map (E.spin R))
  refine ⟨K,hk,?_⟩
  intro w u h i t ht x y l m
  have j : Behind h (E.turnWord R w) := by
    intro z hz
    obtain ⟨z',hz',rfl⟩ := List.mem_map.mp hz
    exact (a z'.1).trans_le (i z' hz')
  have d (z : Spacetime) (p : h+c+t ≤ ⟪n,z⟫_ℝ) : Good ((z,q)::w) := by
    refine List.nodup_cons.mpr ⟨?_,u.spread.good hc⟩
    intro hz
    obtain ⟨r,hr,k⟩ := List.mem_map.mp hz
    change r.1 = z at k
    rw [← k] at p
    linarith [i r hr]
  rw [← E.turn_point R (d x l),← E.turn_point R (d y m)]
  exact b _ (E.turn_placed R u) h j t ht _ _ (by rw [a]; assumption) (by rw [a]; assumption)


end EuclideanData

end Reflected


end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.lateral
#print axioms WilsonPublicCheck.Reflected.EuclideanData.laterally_uniform
#print axioms WilsonPublicCheck.Reflected.EuclideanData.normal
