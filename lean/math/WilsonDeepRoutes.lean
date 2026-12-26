import math.WilsonRoutes
import math.WilsonDepth

/-!
# Routes with a height and a depth

`walk y z n` is the route through the columns 0, …, n at time 0 which crosses the column c at the
height y c in the direction 2 and at the depth z c in the direction 3. To change the depth it first
goes down to height 0, then moves in the direction 3, and then goes up again. So its long vertical
parts are at the random depths, where few other routes meet them. The number of links common to two
routes is at most `both` (`common_walk`), and no link is used twice.

The direction 3 exists for d ≥ 4 only.
-/

set_option autoImplicit false

namespace Theory.WilsonRoutes
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonWords Theory.WilsonPathStep Theory.WilsonStairs Theory.WilsonDepth
noncomputable section

variable [Deep]

theorem site_in (c y z n : ℕ) : site c y z + n • unit 3 = site c y (z+n) := by
  funext a
  rw [Pi.add_apply,WilsonStaircase.unit_steps]
  by_cases h : a = 1
  · simp [site,h,axis31.symm]
  by_cases k : a = 2
  · simp [site,k,axis21,axis32.symm]
  by_cases l : a = 3 <;> simp [site,h,k,l,axis31,axis32]

theorem site_time (c y z : ℕ) : site c y z 0 = 0 := by
  simp [site,axis10.symm,axis20.symm,axis30.symm]

theorem site_inj {c y z c' y' z' : ℕ} (h : site c y z = site c' y' z') :
    c = c' ∧ y = y' ∧ z = z' := by
  have a := congrFun h 1
  have b := congrFun h 2
  have d := congrFun h 3
  simp only [site,ite_true,ite_eq_right axis21,ite_eq_right axis31,ite_eq_right axis32] at a b d
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast d⟩

/-! ## The routes -/

/-- From the height y to the height y' at the depth z. -/
def climb (c z y y' : ℕ) : List Step :=
  if y ≤ y' then lift 2 (site c y z) (y'-y) else drop 2 (site c y' z) (y-y')

/-- From the depth z to the depth z' at height 0. -/
def slide (c z z' : ℕ) : List Step :=
  if z ≤ z' then lift 3 (site c 0 z) (z'-z) else drop 3 (site c 0 z') (z-z')

/-- From (y,z) to (y',z') in the column c. -/
def jog (c y z y' z' : ℕ) : List Step :=
  if z = z' then climb c z y y' else drop 2 (site c 0 z) y ++ (slide c z z' ++ lift 2 (site c 0 z') y')

/-- The route with height y and depth z through the first n columns. -/
def walk (y z : ℕ → ℕ) : ℕ → List Step
  | 0 => []
  | n+1 => walk y z n ++
      ((site n (y n) (z n),1),true) :: jog (n+1) (y n) (z n) (y (n+1)) (z (n+1))

theorem climb_route (c z y y' : ℕ) : Route (site c y z) (climb c z y y') (site c y' z) := by
  unfold climb
  split_ifs with h
  · have r := lift_route 2 (site c y z) (y'-y)
    rwa [site_up,Nat.add_sub_cancel' h] at r
  have r := drop_route 2 (site c y' z) (y-y')
  rwa [site_up,Nat.add_sub_cancel' (not_le.mp h).le] at r

theorem slide_route (c z z' : ℕ) : Route (site c 0 z) (slide c z z') (site c 0 z') := by
  unfold slide
  split_ifs with h
  · have r := lift_route 3 (site c 0 z) (z'-z)
    rwa [site_in,Nat.add_sub_cancel' h] at r
  have r := drop_route 3 (site c 0 z') (z-z')
  rwa [site_in,Nat.add_sub_cancel' (not_le.mp h).le] at r

theorem jog_route (c y z y' z' : ℕ) : Route (site c y z) (jog c y z y' z') (site c y' z') := by
  unfold jog
  split_ifs with h
  · subst h
    exact climb_route c z y y'
  have a := drop_route 2 (site c 0 z) y
  have b := lift_route 2 (site c 0 z') y'
  rw [site_up,zero_add] at a b
  exact a.append ((slide_route c z z').append b)

theorem walk_route (y z : ℕ → ℕ) (n : ℕ) :
    Route (site 0 (y 0) (z 0)) (walk y z n) (site n (y n) (z n)) := by
  induction n with
  | zero => exact Route.nil _
  | succ n ih =>
    refine ih.append ?_
    have o : site n (y n) (z n) + unit 1 = site (n+1) (y n) (z n) := by
      simpa using site_right n (y n) (z n) 1
    have a := Route.cons (a := ((site n (y n) (z n),1),true))
      (l := jog (n+1) (y n) (z n) (y (n+1)) (z (n+1))) (q := site (n+1) (y (n+1)) (z (n+1))) (by
        simpa only [target,ite_true,o] using jog_route (n+1) (y n) (z n) (y (n+1)) (z (n+1)))
    simpa only [source,ite_true] using a

theorem mem_climb {c z y y' : ℕ} {e : Cell} (h : e ∈ (climb c z y y').map Prod.fst) :
    ∃ i ∈ span y y', e = (site c i z,2) := by
  unfold climb at h
  split_ifs at h with k
  · obtain ⟨i,l,r⟩ := mem_lift h
    exact ⟨y+i,Finset.mem_Ico.mpr (by omega),by rw [r,site_up]⟩
  obtain ⟨i,l,r⟩ := mem_drop h
  exact ⟨y'+i,Finset.mem_Ico.mpr (by omega),by rw [r,site_up]⟩

theorem mem_slide {c z z' : ℕ} {e : Cell} (h : e ∈ (slide c z z').map Prod.fst) :
    ∃ i ∈ span z z', e = (site c 0 i,3) := by
  unfold slide at h
  split_ifs at h with k
  · obtain ⟨i,l,r⟩ := mem_lift h
    exact ⟨z+i,Finset.mem_Ico.mpr (by omega),by rw [r,site_in]⟩
  obtain ⟨i,l,r⟩ := mem_drop h
  exact ⟨z'+i,Finset.mem_Ico.mpr (by omega),by rw [r,site_in]⟩

/-- The links of a change of height and depth. -/
theorem mem_jog {c y z y' z' : ℕ} {e : Cell} (h : e ∈ (jog c y z y' z').map Prod.fst) :
    (y ≠ y' ∨ z ≠ z') ∧ ((∃ i < y, e = (site c i z,2)) ∨ (∃ i < y', e = (site c i z',2)) ∨
      ∃ i ∈ span z z', e = (site c 0 i,3)) := by
  unfold jog at h
  split_ifs at h with k
  · obtain ⟨i,hi,r⟩ := mem_climb h
    have hi := Finset.mem_Ico.mp hi
    refine ⟨Or.inl (by omega),?_⟩
    rcases lt_or_ge i y with l | l
    · exact Or.inl ⟨i,l,r⟩
    exact Or.inr (Or.inl ⟨i,by omega,by rw [r,k]⟩)
  refine ⟨Or.inr k,?_⟩
  rw [List.map_append,List.map_append,List.mem_append,List.mem_append] at h
  rcases h with h | h | h
  · obtain ⟨i,l,r⟩ := mem_drop h
    exact Or.inl ⟨i,l,by rw [r,site_up,zero_add]⟩
  · exact Or.inr (Or.inr (mem_slide h))
  obtain ⟨i,l,r⟩ := mem_lift h
  exact Or.inr (Or.inl ⟨i,l,by rw [r,site_up,zero_add]⟩)

theorem mem_walk {y z : ℕ → ℕ} {n : ℕ} {e : Cell} (h : e ∈ (walk y z n).map Prod.fst) :
    (∃ c < n, e = (site c (y c) (z c),1)) ∨ ∃ c < n, Moves y z c ∧
      ((∃ i < y c, e = (site (c+1) i (z c),2)) ∨ (∃ i < y (c+1), e = (site (c+1) i (z (c+1)),2)) ∨
        ∃ i ∈ span (z c) (z (c+1)), e = (site (c+1) 0 i,3)) := by
  induction n with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk,List.map_append,List.mem_append,List.map_cons,List.mem_cons] at h
    rcases h with h | h | h
    · rcases ih h with ⟨c,l,r⟩ | ⟨c,l,r⟩
      · exact Or.inl ⟨c,by omega,r⟩
      exact Or.inr ⟨c,by omega,r⟩
    · exact Or.inl ⟨n,by omega,h⟩
    exact Or.inr ⟨n,by omega,mem_jog h⟩

/-- The links of a route are spatial links at time 0. -/
theorem walk_base {y z : ℕ → ℕ} {n : ℕ} {e : Cell} (h : e ∈ (walk y z n).map Prod.fst) :
    e.1 0 = 0 ∧ e.2 ≠ 0 := by
  rcases mem_walk h with ⟨c,_,rfl⟩ | ⟨c,_,_,⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩⟩
  · exact ⟨site_time c (y c) (z c),axis10⟩
  · exact ⟨site_time (c+1) i (z c),axis20⟩
  · exact ⟨site_time (c+1) i (z (c+1)),axis20⟩
  exact ⟨site_time (c+1) 0 i,axis30⟩

theorem climb_nodup (c z y y' : ℕ) : ((climb c z y y').map Prod.fst).Nodup := by
  unfold climb
  split_ifs
  · exact lift_nodup _ _ _
  exact drop_nodup _ _ _

theorem slide_nodup (c z z' : ℕ) : ((slide c z z').map Prod.fst).Nodup := by
  unfold slide
  split_ifs
  · exact lift_nodup _ _ _
  exact drop_nodup _ _ _

theorem two_three {p q : Axis → ℤ} (h : ((p,2) : Cell) = (q,3)) : False :=
  absurd (congrArg Prod.snd h) axis32.symm

theorem one_two {p q : Axis → ℤ} (h : ((p,1) : Cell) = (q,2)) : False :=
  absurd (congrArg Prod.snd h) axis21.symm

theorem one_three {p q : Axis → ℤ} (h : ((p,1) : Cell) = (q,3)) : False :=
  absurd (congrArg Prod.snd h) axis31.symm

theorem jog_nodup (c y z y' z' : ℕ) : ((jog c y z y' z').map Prod.fst).Nodup := by
  unfold jog
  split_ifs with k
  · exact climb_nodup _ _ _ _
  rw [List.map_append,List.map_append,List.nodup_append,List.nodup_append]
  refine ⟨drop_nodup _ _ _,⟨slide_nodup _ _ _,lift_nodup _ _ _,fun a ha b hb e => ?_⟩,
    fun a ha b hb e => ?_⟩
  · obtain ⟨i,_,r⟩ := mem_slide ha
    obtain ⟨j,_,s⟩ := mem_lift hb
    exact two_three (s.symm.trans (e.symm.trans r))
  obtain ⟨i,_,r⟩ := mem_drop ha
  rw [List.mem_append] at hb
  rcases hb with hb | hb
  · obtain ⟨j,_,s⟩ := mem_slide hb
    exact two_three (r.symm.trans (e.trans s))
  obtain ⟨j,_,s⟩ := mem_lift hb
  rw [site_up] at r s
  exact k (site_inj (congrArg Prod.fst (r.symm.trans (e.trans s)))).2.2

/-- A route uses no link twice. -/
theorem walk_nodup (y z : ℕ → ℕ) (n : ℕ) : ((walk y z n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons]
    refine ⟨ih,⟨fun k => ?_,jog_nodup _ _ _ _ _⟩,fun a ha b hb e => ?_⟩
    · rcases (mem_jog k).2 with ⟨i,_,r⟩ | ⟨i,_,r⟩ | ⟨i,_,r⟩
      · exact one_two r
      · exact one_two r
      exact one_three r
    subst e
    rw [List.mem_cons] at hb
    rcases mem_walk ha with ⟨c,l,r⟩ | ⟨c,l,_,⟨i,_,r⟩ | ⟨i,_,r⟩ | ⟨i,_,r⟩⟩ <;>
      rcases hb with s | s
    · have := (site_inj (congrArg Prod.fst (r.symm.trans s))).1
      omega
    · rcases (mem_jog s).2 with ⟨j,_,s⟩ | ⟨j,_,s⟩ | ⟨j,_,s⟩
      · exact one_two (r.symm.trans s)
      · exact one_two (r.symm.trans s)
      exact one_three (r.symm.trans s)
    · exact one_two (s.symm.trans r)
    · rcases (mem_jog s).2 with ⟨j,_,s⟩ | ⟨j,_,s⟩ | ⟨j,_,s⟩
      · have := (site_inj (congrArg Prod.fst (r.symm.trans s))).1
        omega
      · have := (site_inj (congrArg Prod.fst (r.symm.trans s))).1
        omega
      exact two_three (r.symm.trans s)
    · exact one_two (s.symm.trans r)
    · rcases (mem_jog s).2 with ⟨j,_,s⟩ | ⟨j,_,s⟩ | ⟨j,_,s⟩
      · have := (site_inj (congrArg Prod.fst (r.symm.trans s))).1
        omega
      · have := (site_inj (congrArg Prod.fst (r.symm.trans s))).1
        omega
      exact two_three (r.symm.trans s)
    · exact one_three (s.symm.trans r)
    rcases (mem_jog s).2 with ⟨j,_,s⟩ | ⟨j,_,s⟩ | ⟨j,_,s⟩
    · exact two_three (s.symm.trans r)
    · exact two_three (s.symm.trans r)
    have := (site_inj (congrArg Prod.fst (r.symm.trans s))).1
    omega

/-- The number of common links of two routes. -/
theorem common_walk (y z y' z' : ℕ → ℕ) (n : ℕ) :
    (common (walk y z n) (walk y' z' n)).card ≤ both n y z y' z' := by
  classical
  let A := ((Finset.range n).filter fun c => y c = y' c ∧ z c = z' c).image fun c =>
    ((site c (y c) (z c),1) : Cell)
  let B (c : ℕ) : Finset Cell := if Meets z z' c then
    (Finset.range (y c)).image (fun i => (site (c+1) i (z c),2)) ∪
      (Finset.range (y (c+1))).image (fun i => (site (c+1) i (z (c+1)),2)) else ∅
  let C (c : ℕ) : Finset Cell := (span (z c) (z (c+1))).image fun i => (site (c+1) 0 i,3)
  let W := (Finset.range n).biUnion fun c =>
    if Moves y z c ∧ Moves y' z' c then B c ∪ C c else ∅
  have s : common (walk y z n) (walk y' z' n) ⊆ A ∪ W := by
    intro e he
    obtain ⟨a,b⟩ := Finset.mem_inter.mp he
    rw [names,List.mem_toFinset] at a b
    have put {c d : ℕ} (l : c < n) (x : c = d) (m : Moves y z c) (m' : Moves y' z' d)
        (q : e ∈ B c ∪ C c) : e ∈ A ∪ W := by
      subst x
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr l,by
        rw [ite_eq_left ⟨m,m'⟩]; exact q⟩)
    rcases mem_walk a with ⟨c,l,r⟩ | ⟨c,l,m,u⟩ <;> rcases mem_walk b with ⟨d,l',r'⟩ | ⟨d,l',m',v⟩
    · obtain ⟨x,p,q⟩ := site_inj (congrArg Prod.fst (r.symm.trans r'))
      subst x
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,p,q⟩,r.symm⟩)
    · rcases v with ⟨j,_,r'⟩ | ⟨j,_,r'⟩ | ⟨j,_,r'⟩
      · exact (one_two (r.symm.trans r')).elim
      · exact (one_two (r.symm.trans r')).elim
      exact (one_three (r.symm.trans r')).elim
    · rcases u with ⟨j,_,r⟩ | ⟨j,_,r⟩ | ⟨j,_,r⟩
      · exact (one_two (r'.symm.trans r)).elim
      · exact (one_two (r'.symm.trans r)).elim
      exact (one_three (r'.symm.trans r)).elim
    have meet {c' i j t t' : ℕ} (x : c = c') (r : e = (site (c+1) i t,2))
        (r' : e = (site (c'+1) j t',2)) : t = t' :=
      (site_inj (congrArg Prod.fst (r.symm.trans r'))).2.2
    have col {a a' : Axis} {i j t t' : ℕ} (r : e = (site (c+1) i t,a))
        (r' : e = (site (d+1) j t',a')) : c = d := by
      have := (site_inj (congrArg Prod.fst (r.symm.trans r'))).1
      omega
    have inB (h : Meets z z' c) (q : (∃ i < y c, e = (site (c+1) i (z c),2)) ∨
        ∃ i < y (c+1), e = (site (c+1) i (z (c+1)),2)) : e ∈ B c ∪ C c := by
      refine Finset.mem_union_left _ ?_
      simp only [B,ite_eq_left h]
      rcases q with ⟨i,hi,r⟩ | ⟨i,hi,r⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,r.symm⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,r.symm⟩)
    rcases u with ⟨i,hi,r⟩ | ⟨i,hi,r⟩ | ⟨i,hi,r⟩
    · rcases v with ⟨j,hj,r'⟩ | ⟨j,hj,r'⟩ | ⟨j,hj,r'⟩
      · have x := col r r'
        subst x
        exact put l rfl m m' (inB (Or.inl (meet rfl r r')) (Or.inl ⟨i,hi,r⟩))
      · have x := col r r'
        subst x
        exact put l rfl m m' (inB (Or.inr (Or.inl (meet rfl r r'))) (Or.inl ⟨i,hi,r⟩))
      exact (two_three (r.symm.trans r')).elim
    · rcases v with ⟨j,hj,r'⟩ | ⟨j,hj,r'⟩ | ⟨j,hj,r'⟩
      · have x := col r r'
        subst x
        exact put l rfl m m' (inB (Or.inr (Or.inr (Or.inl (meet rfl r r')))) (Or.inr ⟨i,hi,r⟩))
      · have x := col r r'
        subst x
        exact put l rfl m m' (inB (Or.inr (Or.inr (Or.inr (meet rfl r r')))) (Or.inr ⟨i,hi,r⟩))
      exact (two_three (r.symm.trans r')).elim
    rcases v with ⟨j,hj,r'⟩ | ⟨j,hj,r'⟩ | ⟨j,hj,r'⟩
    · exact (two_three (r'.symm.trans r)).elim
    · exact (two_three (r'.symm.trans r)).elim
    exact put l (col r r') m m' (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,r.symm⟩))
  refine (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun c _ => ?_))))
  have b : (B c).card ≤ if Meets z z' c then y c + y (c+1) else 0 := by
    simp only [B]
    split_ifs
    · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact Finset.card_image_le.trans_eq (Finset.card_range _)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    simp
  by_cases h : Moves y z c ∧ Moves y' z' c
  · rw [ite_eq_left h,ite_eq_left h]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add b Finset.card_image_le)
  rw [ite_eq_right h,ite_eq_right h]
  exact Finset.card_empty.le

/-! ## The holonomy -/

section
variable {G : Type} [Group G]

theorem hol_climb (c z y y' : ℕ) (x : Cell → G) :
    hol (climb c z y y') x = (path 2 (site c 0 z) y x)⁻¹ * path 2 (site c 0 z) y' x := by
  unfold climb
  split_ifs with h
  · have a := path_add 2 (site c 0 z) y (y'-y) x
    rw [Nat.add_sub_cancel' h,site_up,zero_add] at a
    rw [hol_lift,a]
    group
  have a := path_add 2 (site c 0 z) y' (y-y') x
  rw [Nat.add_sub_cancel' (not_le.mp h).le,site_up,zero_add] at a
  rw [hol_drop,a]
  group

theorem hol_slide (c z z' : ℕ) (x : Cell → G) :
    hol (slide c z z') x = (path 3 (site c 0 0) z x)⁻¹ * path 3 (site c 0 0) z' x := by
  unfold slide
  split_ifs with h
  · have a := path_add 3 (site c 0 0) z (z'-z) x
    rw [Nat.add_sub_cancel' h,site_in,zero_add] at a
    rw [hol_lift,a]
    group
  have a := path_add 3 (site c 0 0) z' (z-z') x
  rw [Nat.add_sub_cancel' (not_le.mp h).le,site_in,zero_add] at a
  rw [hol_drop,a]
  group

theorem hol_jog (c y z y' z' : ℕ) (x : Cell → G) :
    hol (jog c y z y' z') x = (rope c y z x)⁻¹ * rope c y' z' x := by
  unfold jog
  split_ifs with h
  · subst h
    rw [hol_climb,rope,rope]
    group
  rw [hol_append,hol_append,hol_drop,hol_slide,hol_lift,rope,rope]
  group

theorem hol_walk (y z : ℕ → ℕ) (n : ℕ) (x : Cell → G) :
    hol (walk y z n) x = (rope 0 (y 0) (z 0) x)⁻¹ * track y z n x * rope n (y n) (z n) x := by
  induction n with
  | zero => simp [walk,hol,track]
  | succ n ih =>
    rw [walk,hol_append,ih,hol,hol_jog,track,rung,ite_eq_left rfl]
    group

/-- The rectangle between two depths at height 0. -/
theorem slab_base (a n z : ℕ) (x : Cell → G) :
    slab a n 0 z x = loop 3 1 (site a 0 0) n z x * path 1 (site a 0 0) n x := by
  rw [slab,loop,site_in,site_right,zero_add]
  simp only [rope,path]
  group

/-- At a constant depth the route is a translated staircase with its two ends. -/
theorem track_deep (y : ℕ → ℕ) (t n : ℕ) (x : Cell → G) :
    track y (fun _ => t) n x = path 3 (site 0 0 0) t x *
      WilsonStaircase.track y n (shift (t • unit 3) x) * (path 3 (site n 0 0) t x)⁻¹ := by
  induction n with
  | zero => simp [track,WilsonStaircase.track]
  | succ n ih =>
    have e (c h : ℕ) : WilsonStaircase.spot c h + t • unit 3 = site c h t := by
      rw [← site_spot,site_in,zero_add]
    rw [track,WilsonStaircase.track,ih,rung,WilsonStaircase.rung]
    simp only [rope,WilsonStaircase.rise,WilsonStaircase.across,path_shift,shift,e]
    group

end

end
end Theory.WilsonRoutes
