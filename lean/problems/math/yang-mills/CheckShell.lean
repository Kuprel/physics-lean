import CheckReturn
import math.WilsonShell

/-!
# Stress insertions on a large shell between two clusters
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

open WilsonShell
variable {L R : ℝ} {b : List C.Token}

def Inside (R : ℝ) (w : Raw C) := ∀ z ∈ w, ‖z.1‖ ≤ R

theorem Inside.below {e : Spacetime} (d : Inside R w) (p : ‖e‖ = 1) : Below e R w := by
  intro z hz
  exact (real_inner_le_norm e _).trans (by rw [p,one_mul]; exact d z hz)

theorem Inside.above {e : Spacetime} (d : Inside R w) (p : ‖e‖ = 1) : Above e (-R) w := by
  have i := d.below (show ‖-e‖ = 1 by rw [norm_neg,p])
  intro z hz
  have a := i z hz
  rw [inner_neg_left] at a
  exact neg_le.mp a

theorem Below.append {e : Spacetime} (a : Below e h u) (f : Below e h w) : Below e h (u++w) :=
  fun z hz => (List.mem_append.mp hz).elim (a z) (f z)

theorem move_move (x y : Spacetime) (w : Raw C) :
    move x (move y w) = move (y+x) w := by simp only [move,List.map_map,comp_def,add_assoc]

theorem move_time (t : ℝ) (w : Raw C) : move (t • up) w = shift t w := by
  rw [shift,EuclideanData.along_eq]
  rfl

theorem add_stress (a : Placed c v u) (f : Inside R u) (m : Room L R c)
    {i : Sector} {x : Spacetime} (j : i.cap L x) (q : C.Token) :
    Placed c (q::v) ((x,q)::u) ∧ Below i.step (L/4-c) ((x,q)::u) := by
  have k := f.below i.unit_normal
  constructor
  · refine ⟨by rw [List.map_cons,a.labels],List.pairwise_cons.mpr ⟨?_,a.spread⟩⟩
    intro z hz
    have y := real_inner_le_norm i.normal (x-z.1)
    rw [i.unit_normal,one_mul,inner_sub_right] at y
    change c ≤ ‖x-z.1‖
    linarith [j.2,k z hz,m.gap.1,m.gap.2]
  intro z hz
  rcases List.mem_cons.mp hz with rfl|p
  · exact (real_inner_le_norm i.step x).trans (by rw [i.unit_step,one_mul]; exact j.1.trans m.first.2)
  exact (f.below i.unit_step z p).trans m.first.1

theorem sliding {i : Sector} {n : ℕ} {d : ℝ}
    (a : Placed c v u) (f : Inside R u) (j : Placed c b w) (o : Inside R w)
    (m : Room L R c) (s : (n:ℝ)*d = L/256) {t : ℝ} (ht : (n:ℝ)*d ≤ t) :
    let z := u ++ move (t • i.step) (shift L w)
    Placed c (v++b) z ∧ Below i.normal R z := by
  have k : 0 ≤ t := by linarith [m.positive]
  have l := (o.above i.unit_step).move (L • up)
  dsimp only
  rw [← move_time]
  constructor
  · refine a.across i.unit_step ((j.moved _).moved _) ((f.below i.unit_step).mono m.first.1) ?_
    apply (l.move _).mono
    rw [inner_smul_right i.step i.step t,real_inner_self_eq_norm_sq,i.unit_step]
    linarith [m.last i s,m.positive,m.margin]
  rw [move_move]
  exact (f.below i.unit_normal).append
    (((o.below i.unit_normal).move _).mono (by linarith [i.clear L t m.positive.le (s ▸ ht)]))

theorem initial {i : Sector} {n : ℕ} {d : ℝ} (o : Inside R w)
    (m : Room L R c) (s : (n:ℝ)*d = L/256) :
    Above i.step (L/4+c+8*n*d) (shift L w) := by
  rw [← move_time]
  exact ((o.above i.unit_step).move _).mono (m.last i s)

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

theorem cap_bound (hα : 0 < α) (f : E.StressTail α) (a b : Axis)
    (hc : 0 < c) (v v' : List C.Token) (i : Sector) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L R : ℝ), Room L R c →
      ∀ (n : ℕ) (d : ℝ), 0 < d → n*d = L/256 →
      Real.exp (-α*(width*L/2)) ≤ (1/32:ℝ)^n →
      (1/2:ℝ)^n ≤ 2 * Real.exp (-WilsonShell.rate α * L) →
      ∀ u w, Placed c v u → Inside R u → Placed c v' w → Inside R w →
      ∀ x y, i.cap L x → i.cap L y →
        |atPoint T (E.tensor a b) (u ++ shift L w) x -
         atPoint T (E.tensor a b) (u ++ shift L w) y| ≤ K * Real.exp (-WilsonShell.rate α * L) := by
  let q := E.tensor a b
  obtain ⟨M,p,k⟩ := E.directional_window hc (q::v) v' i.unit_step
  obtain ⟨A,r,j⟩ := E.stress_normal hα f a b i.unit_normal hc (v++v')
  refine ⟨2*(M+A),by positivity,?_⟩
  intro L R m n d hd e h l u w s t s' t' x y g₁ g₂
  have z := add_stress s t m g₁ q
  have z' := add_stress s t m g₂ q
  have c' := k n d A hd r.le _ _ _ z.1 z'.1 (s'.shifted L) (L/4) z.2 z'.2
    (initial t' m e)
  have b' := c' (by
    intro r' hr' _
    have p' := sliding (i:=i) s t s' t' m e hr'
    have a' := j _ p'.1 R p'.2 _ m.gap.1 x y (m.gap.2.trans g₁.2) (m.gap.2.trans g₂.2)
    rw [mul_comm _ A]
    exact a'.trans (mul_le_mul_of_nonneg_left h r.le))
  apply b'.trans
  rw [mul_right_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right l (by positivity)

/-- A bound on every point of the annulus relative to a single
reference point. No plane separating both clusters from a given
point of the annulus is assumed. -/
theorem shell_bound (hα : 0 < α) (f : E.StressTail α) (a b : Axis)
    (hc : 0 < c) (r : 0 ≤ R) (v v' : List C.Token) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L : ℝ in atTop,
      ∀ u w, Placed c v u → Inside R u → Placed c v' w → Inside R w →
      ∀ x : Spacetime, L/16 ≤ ‖x‖ → ‖x‖ ≤ L/8 →
        |atPoint T (E.tensor a b) (u ++ shift L w) x -
         atPoint T (E.tensor a b) (u ++ shift L w) (Sector.anchor L)| ≤
            M * Real.exp (-WilsonShell.rate α * L) := by
  choose K p j using fun i => E.cap_bound hα f a b hc v v' i
  let P := ∑ i, K i
  have k (i : Sector) : K i ≤ P :=
    Finset.single_le_sum (fun z _ => (p z).le) (Finset.mem_univ i)
  have q : 0 < P := (p .east).trans_le (k _)
  refine ⟨2*P,by positivity,?_⟩
  filter_upwards [room r hc,WilsonShell.select hα] with L m s
  obtain ⟨n,d,u',e,g₁,g₂⟩ := s
  intro u w hu iu hw iw x z z'
  rw [mul_assoc]
  apply WilsonShell.shell m.positive (atPoint T (E.tensor a b) (u++shift L w)) _ z z'
  intro i y y' hy hy'
  exact (j i L R m n d u' e g₁ g₂ u w hu iu hw iw y y' hy hy').trans
    (mul_le_mul_of_nonneg_right (k i) (Real.exp_pos _).le)

end EuclideanData

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.cap_bound
#print axioms WilsonPublicCheck.Reflected.EuclideanData.shell_bound
