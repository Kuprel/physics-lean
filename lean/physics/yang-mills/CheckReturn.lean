import CheckStress

/-!
# Moving a group of insertions back to its original position

Both sides of the cut can vary with the size of the displacement.
Uniformity uses only fixed field lists and a fixed minimum separation
within each list and from the plane.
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

def contrast (T : Hierarchy C) (x z w : Raw C) :=
  (read T none (x++w)).re - (read T none (z++w)).re

def Below (e : Spacetime) (h : ℝ) (w : Raw C) : Prop :=
  ∀ z ∈ w, ⟪e,z.1⟫_ℝ ≤ h

def Above (e : Spacetime) (h : ℝ) (w : Raw C) : Prop :=
  ∀ z ∈ w, h ≤ ⟪e,z.1⟫_ℝ

theorem Below.mono {e : Spacetime} {s : ℝ} (a : Below e h w) (j : h ≤ s) : Below e s w :=
  fun z hz => (a z hz).trans j

theorem Above.mono {e : Spacetime} {s : ℝ} (a : Above e h w) (j : s ≤ h) : Above e s w :=
  fun z hz => j.trans (a z hz)

theorem Below.move {e : Spacetime} (a : Below e h w) (x : Spacetime) :
    Below e (h+⟪e,x⟫_ℝ) (move x w) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  simpa only [inner_add_right] using add_le_add_left (a y hy) ⟪e,x⟫_ℝ

theorem Above.move {e : Spacetime} (a : Above e h w) (x : Spacetime) :
    Above e (h+⟪e,x⟫_ℝ) (move x w) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  simpa only [inner_add_right] using add_le_add_left (a y hy) ⟪e,x⟫_ℝ

theorem Placed.across {e : Spacetime} (he : ‖e‖ = 1) {b : List C.Token}
    (a : Placed c v u) (j : Placed c b w) (i : Below e h u) (k : Above e (h+c) w) :
    Placed c (v++b) (u++w) := by
  apply a.append j
  intro x hx y hy
  rw [norm_sub_rev]
  have f := real_inner_le_norm e (y.1-x.1)
  rw [he,one_mul,inner_sub_right] at f
  linarith [i x hx,k y hy]

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

theorem read_front (hc : 0 < c) (a : Spread c u) (i : Behind (-c) u)
    (y : Front C) {t : ℝ} (p : 0 ≤ t) :
    E.flow.K t (E.back hc a i) y = (read T none (u ++ shift t y.val)).re := by
  rw [E.kernel_read p,back]
  simp only [reflected_twice]

include E

/-- In the original time coordinate, use the unshifted positive
and negative half-spaces as initial data. -/
theorem time_window (hc : 0 < c) (v b : List C.Token) :
    ∃ M : ℝ, 0 < M ∧
      ∀ x z w, Placed c v x → Placed c v z → Placed c b w →
      Behind (-c) x → Behind (-c) z → Ahead c w →
      ∀ (n : ℕ) (d K : ℝ), 0 < d → 0 ≤ K →
      (∀ t : ℝ, 9*n*d ≤ t → t ≤ 10*n*d →
        |contrast T x z (shift t w)| ≤ (1/32:ℝ)^n*K) →
      |contrast T x z (shift (8*n*d) w)| ≤ (1/2:ℝ)^n*(M+K) := by
  obtain ⟨A,p,u⟩ := E.back_bound c hc v
  obtain ⟨B',q,r⟩ := E.front_bound c hc b
  refine ⟨(4*A+B')/2,by positivity,?_⟩
  intro x z w a f g' i j k n d K hd hK h
  let X := E.back hc a.spread i
  let Z := E.back hc f.spread j
  let W : Front C := ⟨w,k.future g'.spread hc⟩
  let U := sub (atom X) 1 (atom Z)
  have m : (E.flow.read 0 U U + E.flow.read 0 (atom W) (atom W))/2 ≤ (4*A+B')/2 := by
    simp only [U,Flow.read,E.kernel_zero,left,right,atom_pair,one_mul]
    have r' := (abs_le.mp (r W W g' g' k k)).2
    dsimp only [X,Z]
    linarith only [(abs_le.mp (u x x a a i i)).2,(abs_le.mp (u x z a f i j)).1,
      (abs_le.mp (u z x f a j i)).1,(abs_le.mp (u z z f f j j)).2,r']
  have e (t : ℝ) (ht : 0 ≤ t) :
      E.flow.read t U (atom W) = contrast T x z (shift t w) := by
    simp only [U,Flow.read,left,atom_pair,one_mul,X,Z,E.read_front hc _ _ _ ht]
    rfl
  rw [← e _ (by positivity)]
  apply E.flow.extrapolate hd _ _ m hK n
  intro t l s
  rw [e _ (le_trans (by positivity) l)]
  exact h t l s

theorem retract (hc : 0 < c) (v b : List C.Token) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (d K : ℝ), 0 < d → 0 ≤ K →
      ∀ x z w, Placed c v x → Placed c v z → Placed c b w →
      ∀ h, Behind (h-c) x → Behind (h-c) z → Ahead (h+c+8*n*d) w →
      (∀ t : ℝ, n*d ≤ t → t ≤ 2*n*d →
        |contrast T x z (shift t w)| ≤ (1/32:ℝ)^n*K) →
      |contrast T x z w| ≤ (1/2:ℝ)^n*(M+K) := by
  obtain ⟨M,m,r⟩ := E.time_window hc v b
  refine ⟨M,m,?_⟩
  intro n d K hd hK x z w a f g' h i j k u
  let s := 8*n*d
  have p : 0 ≤ s := by dsimp [s]; positivity
  have e (t : ℝ) (ht : s ≤ t) (y) (l : Placed c v y) (o : Behind (h-c) y) :
      read T none (shift (-h) y ++ shift t (shift (-h-s) w)) =
        read T none (y ++ shift (t-s) w) := by
    have o' : Ahead (h-c+c) (shift (t-s) w) := by
      apply (k.shifted _).mono
      change h-c+c ≤ h+c+s+(t-s)
      linarith
    have a' := l.sides (g'.shifted _) o o'
    rw [← stationary_time E.lattice E.readings (a'.spread.good hc) (-h),shift_append,shift_shift,
      shift_shift,show -h-s+t = t-s + -h by ring]
  have b' (t : ℝ) (ht : s ≤ t) :
      contrast T (shift (-h) x) (shift (-h) z) (shift t (shift (-h-s) w)) =
        contrast T x z (shift (t-s) w) := by
    rw [contrast,contrast,e t ht x a i,e t ht z f j]
  have z' := r _ _ _ (a.shifted (-h)) (f.shifted (-h)) (g'.shifted (-h-s))
    ((i.shifted _).mono (by linarith)) ((j.shifted _).mono (by linarith))
    ((k.shifted _).mono (by unfold s; linarith)) n d K hd hK
  have j' : 0 ≤ (n:ℝ)*d := by positivity
  have l := z' (by
    intro t ht h'
    rw [b' t (by unfold s; linarith)]
    exact u _ (by unfold s; linarith) (by unfold s; linarith))
  rwa [b' _ le_rfl,show 8*n*d-s = 0 by unfold s; ring,shift_zero] at l

theorem directional_window (hc : 0 < c) (v b : List C.Token)
    {e : Spacetime} (he : ‖e‖ = 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (d K : ℝ), 0 < d → 0 ≤ K →
      ∀ x z w, Placed c v x → Placed c v z → Placed c b w →
      ∀ h, Below e (h-c) x → Below e (h-c) z → Above e (h+c+8*n*d) w →
      (∀ t : ℝ, n*d ≤ t → t ≤ 2*n*d →
        |contrast T x z (move (t • e) w)| ≤ (1/32:ℝ)^n*K) →
      |contrast T x z w| ≤ (1/2:ℝ)^n*(M+K) := by
  obtain ⟨R,r,s⟩ := turn timeAxis he
  obtain ⟨M,m,u⟩ := E.retract hc (v.map (E.spin R)) (b.map (E.spin R))
  refine ⟨M,m,?_⟩
  intro n d K hd hK x z w a f g' h i j k l
  have q : 0 ≤ 8*n*d := by positivity
  have y (p : Raw C) (o : Below e (h-c) p) : Behind (h-c) (E.turnWord R p) := by
    intro e' t
    obtain ⟨z',hz',rfl⟩ := List.mem_map.mp t
    exact (s z'.1).trans_le (o _ hz')
  have k' : Ahead (h+c+8*n*d) (E.turnWord R w) := by
    intro e' t
    obtain ⟨z',hz',rfl⟩ := List.mem_map.mp t
    exact (k _ hz').trans_eq (s z'.1).symm
  have b' (w' : Raw C) (a' : Placed c b w') (o : Above e (h-c+c) w') :
      contrast T (E.turnWord R x) (E.turnWord R z) (E.turnWord R w') = contrast T x z w' := by
    rw [contrast,← E.turn_append,← E.turn_append,
      E.turn_read _ ((a.across he a' i o).spread.good hc),
      E.turn_read _ ((f.across he a' j o).spread.good hc)]
    rfl
  rw [← b' w g' (k.mono (by linarith))]
  apply u n d K hd hK _ _ _ (E.turn_placed _ a) (E.turn_placed _ f) (E.turn_placed _ g')
    h (y _ i) (y _ j) k'
  intro t ht ht'
  have z' : Above e (h-c+c) (move (t • e) w) := by
    apply (k.move _).mono
    rw [inner_smul_right,real_inner_self_eq_norm_sq,he]
    linarith [show 0 ≤ (n:ℝ)*d by positivity]
  have a' : shift t (E.turnWord R w) = E.turnWord R (move (t • e) w) := by
    rw [E.turn_move,map_smul,r,shift,along_eq]
  rw [a',b' _ (g'.moved _) z']
  exact l t ht ht'

end EuclideanData

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.time_window
#print axioms WilsonPublicCheck.Reflected.EuclideanData.retract
#print axioms WilsonPublicCheck.Reflected.EuclideanData.directional_window
