import math.WilsonPathStep
import math.WilsonStairs

/-!
# Staircases on the lattice

`stair h n` is the route through the columns 0, …, n of the plane of the axes 1 and 2 at time 0
which crosses the column c at height h c. It uses no link twice, and the number of links common
to two such routes is at most `shared` (`common_stair`).

Where the height is constant, the route can be pushed down to height 0 at the price of one
rectangular loop. So the holonomy of a staircase is close to that of the straight line: the
distance is at most the sum of the distances of these loops from the identity (`stair_flat`).
-/

set_option autoImplicit false

namespace Theory.WilsonStaircase
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonWords Theory.WilsonPathStep Theory.WilsonStairs
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

variable [Extra]

/-! ## The links -/

/-- The site in the column c at height y. -/
def spot (c y : ℕ) : Axis → ℤ := fun a => if a = 1 then (c:ℤ) else if a = 2 then (y:ℤ) else 0

/-- The horizontal link from the column c to the next one. -/
def across (c y : ℕ) : Cell := (spot c y,1)

/-- The vertical link in the column c above the height y. -/
def upward (c y : ℕ) : Cell := (spot c y,2)

theorem unit_steps (n : ℕ) (a b : Axis) : (n • unit b : Axis → ℤ) a = if a = b then (n:ℤ) else 0 := by
  rw [Pi.smul_apply,unit,Pi.single_apply]
  split_ifs <;> simp

theorem spot_right (c y n : ℕ) : spot c y + n • unit 1 = spot (c+n) y := by
  funext a
  rw [Pi.add_apply,unit_steps]
  by_cases h : a = 1 <;> simp [spot,h]

theorem spot_up (c y n : ℕ) : spot c y + n • unit 2 = spot c (y+n) := by
  funext a
  rw [Pi.add_apply,unit_steps]
  by_cases h : a = 1
  · simp [spot,h,axis21.symm]
  by_cases k : a = 2 <;> simp [spot,h,k,axis21]

theorem spot_right_one (c y : ℕ) : spot c y + unit 1 = spot (c+1) y := by
  simpa using spot_right c y 1

theorem spot_up_one (c y : ℕ) : spot c y + unit 2 = spot c (y+1) := by
  simpa using spot_up c y 1

theorem spot_zero : spot 0 0 = 0 := by
  funext a
  simp [spot]

theorem spot_time (c y : ℕ) : spot c y 0 = 0 := by simp [spot,axis10.symm,axis20.symm]

theorem spot_inj {c y c' y' : ℕ} (h : spot c y = spot c' y') : c = c' ∧ y = y' := by
  have a := congrFun h 1
  have b := congrFun h 2
  simp only [spot,ite_true,ite_eq_right axis21] at a b
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

theorem across_inj {c y c' y' : ℕ} (h : across c y = across c' y') : c = c' ∧ y = y' :=
  spot_inj (congrArg Prod.fst h)

theorem upward_inj {c y c' y' : ℕ} (h : upward c y = upward c' y') : c = c' ∧ y = y' :=
  spot_inj (congrArg Prod.fst h)

theorem across_ne (c y c' y' : ℕ) : across c y ≠ upward c' y' := fun h =>
  absurd (congrArg Prod.snd h) axis21.symm

/-! ## The routes -/

/-- n vertical links upwards from the height y. -/
def up (c y : ℕ) : ℕ → List Step
  | 0 => []
  | n+1 => up c y n ++ [(upward c (y+n),true)]

/-- n vertical links downwards to the height y. -/
def down (c y : ℕ) : ℕ → List Step
  | 0 => []
  | n+1 => (upward c (y+n),false) :: down c y n

/-- The vertical route in the column c from the height y to the height z. -/
def climb (c y z : ℕ) : List Step := if y ≤ z then up c y (z-y) else down c z (y-z)

/-- The staircase with heights h through the first n columns. -/
def stair (h : ℕ → ℕ) : ℕ → List Step
  | 0 => []
  | n+1 => stair h n ++ (across n (h n),true) :: climb (n+1) (h n) (h (n+1))

theorem up_route (c y n : ℕ) : Route (spot c y) (up c y n) (spot c (y+n)) := by
  induction n with
  | zero => exact Route.nil _
  | succ n ih =>
    refine ih.append ?_
    have a := Route.cons (a := (upward c (y+n),true)) (Route.nil _)
    simp only [source,target,ite_true,upward,spot_up_one] at a
    exact a

theorem down_route (c y n : ℕ) : Route (spot c (y+n)) (down c y n) (spot c y) := by
  induction n with
  | zero => exact Route.nil _
  | succ n ih =>
    have a := Route.cons (a := (upward c (y+n),false)) (l := down c y n) (q := spot c y)
      (by simpa only [target,Bool.false_eq_true,ite_false,upward] using ih)
    simp only [source,Bool.false_eq_true,ite_false,upward,spot_up_one] at a
    exact a

theorem climb_route (c y z : ℕ) : Route (spot c y) (climb c y z) (spot c z) := by
  unfold climb
  split_ifs with h
  · simpa [Nat.add_sub_cancel' h] using up_route c y (z-y)
  simpa [Nat.add_sub_cancel' (not_le.mp h).le] using down_route c z (y-z)

theorem stair_route (h : ℕ → ℕ) (n : ℕ) :
    Route (spot 0 (h 0)) (stair h n) (spot n (h n)) := by
  induction n with
  | zero => exact Route.nil _
  | succ n ih =>
    refine ih.append ?_
    have a := Route.cons (a := (across n (h n),true)) (l := climb (n+1) (h n) (h (n+1)))
      (q := spot (n+1) (h (n+1))) (by
        simpa only [target,ite_true,across,spot_right_one] using climb_route (n+1) (h n) (h (n+1)))
    simpa only [source,ite_true,across] using a

theorem mem_up {c y n : ℕ} {e : Cell} (h : e ∈ (up c y n).map Prod.fst) :
    ∃ i, y ≤ i ∧ i < y+n ∧ e = upward c i := by
  induction n with
  | zero => simp [up] at h
  | succ n ih =>
    rw [up,List.map_append,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i,a,b,r⟩ := ih h
      exact ⟨i,a,by omega,r⟩
    exact ⟨y+n,by omega,by omega,by simpa using h⟩

theorem mem_down {c y n : ℕ} {e : Cell} (h : e ∈ (down c y n).map Prod.fst) :
    ∃ i, y ≤ i ∧ i < y+n ∧ e = upward c i := by
  induction n with
  | zero => simp [down] at h
  | succ n ih =>
    rw [down,List.map_cons,List.mem_cons] at h
    rcases h with h | h
    · exact ⟨y+n,by omega,by omega,h⟩
    obtain ⟨i,a,b,r⟩ := ih h
    exact ⟨i,a,by omega,r⟩

theorem mem_climb {c y z : ℕ} {e : Cell} (h : e ∈ (climb c y z).map Prod.fst) :
    ∃ i ∈ span y z, e = upward c i := by
  unfold climb at h
  split_ifs at h with k
  · obtain ⟨i,a,b,r⟩ := mem_up h
    exact ⟨i,Finset.mem_Ico.mpr (by omega),r⟩
  obtain ⟨i,a,b,r⟩ := mem_down h
  exact ⟨i,Finset.mem_Ico.mpr (by omega),r⟩

theorem mem_stair {h : ℕ → ℕ} {n : ℕ} {e : Cell} (k : e ∈ (stair h n).map Prod.fst) :
    (∃ c < n, e = across c (h c)) ∨
      ∃ c < n, ∃ i ∈ span (h c) (h (c+1)), e = upward (c+1) i := by
  induction n with
  | zero => simp [stair] at k
  | succ n ih =>
    rw [stair,List.map_append,List.mem_append,List.map_cons,List.mem_cons] at k
    rcases k with k | k | k
    · rcases ih k with ⟨c,a,r⟩ | ⟨c,a,r⟩
      · exact Or.inl ⟨c,by omega,r⟩
      exact Or.inr ⟨c,by omega,r⟩
    · exact Or.inl ⟨n,by omega,k⟩
    exact Or.inr ⟨n,by omega,mem_climb k⟩

theorem up_nodup (c y n : ℕ) : ((up c y n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [up]
  | succ n ih =>
    rw [up,List.map_append,List.nodup_append]
    refine ⟨ih,by simp,fun a ha b hb e => ?_⟩
    obtain ⟨i,_,l,r⟩ := mem_up ha
    have s : b = upward c (y+n) := by simpa using hb
    have := (upward_inj (r.symm.trans (e.trans s))).2
    omega

theorem down_nodup (c y n : ℕ) : ((down c y n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [down]
  | succ n ih =>
    rw [down,List.map_cons,List.nodup_cons]
    refine ⟨fun k => ?_,ih⟩
    obtain ⟨i,_,l,r⟩ := mem_down k
    have := (upward_inj r).2
    omega

theorem climb_nodup (c y z : ℕ) : ((climb c y z).map Prod.fst).Nodup := by
  unfold climb
  split_ifs
  · exact up_nodup _ _ _
  exact down_nodup _ _ _

/-- A staircase uses no link twice. -/
theorem stair_nodup (h : ℕ → ℕ) (n : ℕ) : ((stair h n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [stair]
  | succ n ih =>
    rw [stair,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons]
    refine ⟨ih,⟨fun k => ?_,climb_nodup _ _ _⟩,fun a ha b hb e => ?_⟩
    · obtain ⟨i,_,r⟩ := mem_climb k
      exact across_ne _ _ _ _ r
    subst e
    rw [List.mem_cons] at hb
    rcases mem_stair ha with ⟨c,l,r⟩ | ⟨c,l,i,_,r⟩ <;> rcases hb with s | s
    · have := (across_inj (r.symm.trans s)).1
      omega
    · obtain ⟨i,_,s⟩ := mem_climb s
      exact across_ne _ _ _ _ (r.symm.trans s)
    · exact across_ne _ _ _ _ (s.symm.trans r)
    obtain ⟨i,_,s⟩ := mem_climb s
    have := (upward_inj (r.symm.trans s)).1
    omega

/-- The links of a staircase are spatial links at time 0. -/
theorem stair_base {h : ℕ → ℕ} {n : ℕ} {e : Cell} (k : e ∈ (stair h n).map Prod.fst) :
    e.1 0 = 0 ∧ e.2 ≠ 0 := by
  rcases mem_stair k with ⟨c,_,rfl⟩ | ⟨c,_,i,_,rfl⟩
  · exact ⟨spot_time c (h c),axis10⟩
  exact ⟨spot_time (c+1) i,axis20⟩

/-- The number of common links of two staircases. -/
theorem common_stair (h k : ℕ → ℕ) (n : ℕ) :
    (common (stair h n) (stair k n)).card ≤ shared n h k := by
  classical
  let A := ((Finset.range n).filter fun c => h c = k c).image fun c => across c (h c)
  let B := (Finset.range n).biUnion fun c =>
    if k c ≠ k (c+1) then (span (h c) (h (c+1))).image (upward (c+1)) else ∅
  have s : common (stair h n) (stair k n) ⊆ A ∪ B := by
    intro e he
    obtain ⟨a,b⟩ := Finset.mem_inter.mp he
    rw [names,List.mem_toFinset] at a b
    rcases mem_stair a with ⟨c,l,r⟩ | ⟨c,l,i,hi,r⟩ <;>
      rcases mem_stair b with ⟨d,l',r'⟩ | ⟨d,l',i',hi',r'⟩
    · obtain ⟨x,y⟩ := across_inj (r.symm.trans r')
      subst x
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,y⟩,r.symm⟩)
    · exact absurd (r.symm.trans r') (across_ne _ _ _ _)
    · exact absurd (r'.symm.trans r) (across_ne _ _ _ _)
    obtain ⟨x,y⟩ := upward_inj (r.symm.trans r')
    have x : c = d := by omega
    subst x
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr l,?_⟩)
    have q : k c ≠ k (c+1) := by
      intro z
      have := Finset.mem_Ico.mp hi'
      omega
    rw [ite_eq_left q]
    exact Finset.mem_image.mpr ⟨i,hi,r.symm⟩
  refine (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun c _ => ?_))))
  split_ifs
  · exact Finset.card_image_le
  simp

/-! ## The holonomy of a staircase -/

section
variable {G : Type} [Group G]

/-- The holonomy of the vertical line in the column c from height 0 to height y. -/
def rise (c y : ℕ) (x : Cell → G) : G := path 2 (spot c 0) y x

theorem rise_zero (c : ℕ) (x : Cell → G) : rise c 0 x = 1 := rfl

theorem rise_succ (c y : ℕ) (x : Cell → G) : rise c (y+1) x = rise c y x * x (upward c y) := by
  rw [rise,path,spot_up,zero_add]
  rfl

theorem hol_up (c y n : ℕ) (x : Cell → G) :
    hol (up c y n) x = (rise c y x)⁻¹ * rise c (y+n) x := by
  induction n with
  | zero => simp [up,hol]
  | succ n ih =>
    rw [up,hol_append,ih,← add_assoc,rise_succ]
    simp [hol,mul_assoc]

theorem hol_down (c y n : ℕ) (x : Cell → G) :
    hol (down c y n) x = (rise c (y+n) x)⁻¹ * rise c y x := by
  induction n with
  | zero => simp [down,hol]
  | succ n ih =>
    rw [down,hol,ih,← add_assoc,rise_succ]
    simp [mul_assoc]

theorem hol_climb (c y z : ℕ) (x : Cell → G) :
    hol (climb c y z) x = (rise c y x)⁻¹ * rise c z x := by
  unfold climb
  split_ifs with h
  · rw [hol_up,Nat.add_sub_cancel' h]
  rw [hol_down,Nat.add_sub_cancel' (not_le.mp h).le]

/-- A horizontal link at height y, seen from height 0 along the vertical lines. -/
def rung (c y : ℕ) (x : Cell → G) : G := rise c y x * x (across c y) * (rise (c+1) y x)⁻¹

/-- The product of the first n links of the staircase, seen from height 0. -/
def track (h : ℕ → ℕ) : ℕ → (Cell → G) → G
  | 0, _ => 1
  | n+1, x => track h n x * rung n (h n) x

theorem hol_stair (h : ℕ → ℕ) (n : ℕ) (x : Cell → G) :
    hol (stair h n) x = (rise 0 (h 0) x)⁻¹ * track h n x * rise n (h n) x := by
  induction n with
  | zero => simp [stair,hol,track]
  | succ n ih =>
    rw [stair,hol_append,ih,hol,hol_climb,track,rung,ite_eq_left rfl]
    group

/-- A piece of constant height. -/
theorem track_piece {h : ℕ → ℕ} {a s : ℕ} (n : ℕ) (k : ∀ c, a ≤ c → c < a+n → h c = s)
    (x : Cell → G) : track h (a+n) x =
      track h a x * (rise a s x * path 1 (spot a s) n x * (rise (a+n) s x)⁻¹) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [← add_assoc,track,ih fun c l r => k c l (by omega),k (a+n) (by omega) (by omega),rung,path,
      spot_right]
    change _ * _ * (_ * x (across (a+n) s) * _) = _ * (_ * (_ * x (across (a+n) s)) * _)
    group

/-- The rectangle under a piece of constant height. -/
theorem piece_loop (a s n : ℕ) (x : Cell → G) :
    rise a s x * path 1 (spot a s) n x * (rise (a+n) s x)⁻¹ =
      loop 2 1 (spot a 0) n s x * path 1 (spot a 0) n x := by
  rw [loop,spot_up,spot_right,zero_add]
  simp only [rise]
  group

theorem track_flat (n : ℕ) (x : Cell → G) : track (fun _ => 0) n x = path 1 (spot 0 0) n x := by
  have h := track_piece (h := fun _ => 0) (a := 0) (s := 0) n (fun _ _ _ => rfl) x
  rw [zero_add] at h
  rw [h]
  simp [track,rise_zero]

variable {N : Type} [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)

/-- **Pushing a staircase down to height 0.** The pieces of constant height are the intervals
between the points b i, with heights s i. -/
theorem track_dist {h b s : ℕ → ℕ} {m : ℕ} (b0 : b 0 = 0) (mono : ∀ i < m, b i ≤ b (i+1))
    (k : ∀ i < m, ∀ c, b i ≤ c → c < b (i+1) → h c = s i) (x : Cell → G) :
    ‖R.ρ (track h (b m) x) - R.ρ (track (fun _ => 0) (b m) x)‖ ≤
      ∑ i ∈ Finset.range m,
        ‖R.ρ (loop 2 1 (spot (b i) 0) (b (i+1) - b i) (s i) x) - 1‖ := by
  induction m with
  | zero => simp [b0,track]
  | succ m ih =>
    have e : b (m+1) = b m + (b (m+1) - b m) := by have := mono m (by omega); omega
    have p := track_piece (h := h) (a := b m) (s := s m) (b (m+1) - b m)
      (fun c l r => k m (by omega) c l (by omega)) x
    have q := track_piece (h := fun _ => 0) (a := b m) (s := 0) (b (m+1) - b m)
      (fun _ _ _ => rfl) x
    rw [piece_loop,← e] at p q
    have f : loop 2 1 (spot (b m) 0) (b (m+1) - b m) 0 x = 1 := by
      rw [loop]
      simp [path]
    rw [f,one_mul] at q
    rw [p,q,Finset.sum_range_succ]
    refine (norm_mul_sub R _ _ _ _).trans (add_le_add (ih (fun i hi => mono i (by omega))
      fun i hi => k i (by omega)) ?_)
    rw [← norm_ratio,mul_inv_cancel_right]

/-- The holonomy of a random staircase is close to that of the straight line. -/
theorem stair_flat {J n : ℕ} (hn : 4 * 2^J ≤ n) (S U : ℕ) (x : Cell → G) :
    ‖R.ρ (hol (stair (height J n S U) n) x) - R.ρ (hol (stair (fun _ => 0) n) x)‖ ≤
      ∑ i ∈ Finset.range (2*J+1), ‖R.ρ (loop 2 1 (spot (mark J n U i) 0)
        (mark J n U (i+1) - mark J n U i) (S % 2^(rank J i)) x) - 1‖ := by
  have a : hol (stair (height J n S U) n) x = track (height J n S U) n x := by
    rw [hol_stair,height_zero,height_end,rise_zero,rise_zero]
    simp
  have c : hol (stair (fun _ => 0) n) x = track (fun _ => 0) n x := by
    rw [hol_stair]
    simp [rise_zero]
  have t := track_dist R (h := height J n S U) (b := mark J n U)
    (s := fun i => S % 2^(rank J i)) (m := 2*J+1) (mark_zero J n U)
    (fun i hi => mark_mono hn U (by omega))
    (fun i hi c l r => height_level hn S U (by omega) l r) x
  rw [mark_end] at t
  rw [a,c]
  exact t

end

end
end Theory.WilsonStaircase
