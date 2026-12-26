import math.WilsonTension

/-!
# Straight pieces and slabs on the lattice

`lift a p n` is the straight route with n links in the direction a, and `drop a p n` is the same
route backwards. `track y z n` is the holonomy of a route through the columns 0, …, n at time 0
which crosses the column c at the height y c in the direction 2 and at the depth z c in the direction
3, seen from height and depth 0. It is a product of slabs, one for each piece on which y and z are
constant (`track_piece`). Two slabs over the same columns which differ in the height differ by a
rectangular loop (`slab_down`). At depth 0 the route is a staircase in a plane (`track_stair`).

Everything here holds in all dimensions d ≥ 3, where for d = 3 only the depth 0 has a meaning.
-/

set_option autoImplicit false

namespace Theory.WilsonRoutes
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonPathStep
noncomputable section

variable [Extra]

/-! ## Straight pieces -/

/-- n links in the direction a, starting at p. -/
def lift (a : Axis) (p : Axis → ℤ) : ℕ → List Step
  | 0 => []
  | n+1 => lift a p n ++ [((p + n • unit a,a),true)]

/-- The same links, in the opposite order and direction. -/
def drop (a : Axis) (p : Axis → ℤ) : ℕ → List Step
  | 0 => []
  | n+1 => ((p + n • unit a,a),false) :: drop a p n

theorem lift_route (a : Axis) (p : Axis → ℤ) (n : ℕ) : Route p (lift a p n) (p + n • unit a) := by
  induction n with
  | zero =>
    rw [zero_smul,add_zero]
    exact Route.nil p
  | succ n ih =>
    refine ih.append ?_
    have r := Route.cons (a := ((p + n • unit a,a),true)) (Route.nil _)
    simp only [source,target,ite_true] at r
    rwa [add_assoc,← succ_nsmul] at r

theorem drop_route (a : Axis) (p : Axis → ℤ) (n : ℕ) : Route (p + n • unit a) (drop a p n) p := by
  induction n with
  | zero =>
    rw [zero_smul,add_zero]
    exact Route.nil p
  | succ n ih =>
    have r := Route.cons (a := ((p + n • unit a,a),false)) (l := drop a p n) (q := p)
      (by simpa only [target,Bool.false_eq_true,ite_false] using ih)
    simp only [source,Bool.false_eq_true,ite_false] at r
    rwa [add_assoc,← succ_nsmul] at r

theorem mem_lift {a : Axis} {p : Axis → ℤ} {n : ℕ} {e : Cell} (h : e ∈ (lift a p n).map Prod.fst) :
    ∃ i < n, e = (p + i • unit a,a) := by
  induction n with
  | zero => simp [lift] at h
  | succ n ih =>
    rw [lift,List.map_append,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i,l,r⟩ := ih h
      exact ⟨i,by omega,r⟩
    exact ⟨n,by omega,by simpa using h⟩

theorem mem_drop {a : Axis} {p : Axis → ℤ} {n : ℕ} {e : Cell} (h : e ∈ (drop a p n).map Prod.fst) :
    ∃ i < n, e = (p + i • unit a,a) := by
  induction n with
  | zero => simp [drop] at h
  | succ n ih =>
    rw [drop,List.map_cons,List.mem_cons] at h
    rcases h with h | h
    · exact ⟨n,by omega,h⟩
    obtain ⟨i,l,r⟩ := ih h
    exact ⟨i,by omega,r⟩

theorem line_inj {a : Axis} {p : Axis → ℤ} {i j : ℕ} (h : p + i • unit a = p + j • unit a) :
    i = j := by
  have k (i : ℕ) : (i • unit a : Axis → ℤ) a = i := by simp [unit]
  have := congrFun h a
  rw [Pi.add_apply,Pi.add_apply,k,k] at this
  omega

theorem lift_nodup (a : Axis) (p : Axis → ℤ) (n : ℕ) : ((lift a p n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [lift]
  | succ n ih =>
    rw [lift,List.map_append,List.nodup_append]
    refine ⟨ih,by simp,fun b hb c hc e => ?_⟩
    obtain ⟨i,l,r⟩ := mem_lift hb
    have s : c = (p + n • unit a,a) := by simpa using hc
    have := line_inj (congrArg Prod.fst (r.symm.trans (e.trans s)))
    omega

theorem drop_nodup (a : Axis) (p : Axis → ℤ) (n : ℕ) : ((drop a p n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [drop]
  | succ n ih =>
    rw [drop,List.map_cons,List.nodup_cons]
    refine ⟨fun k => ?_,ih⟩
    obtain ⟨i,l,r⟩ := mem_drop k
    have := line_inj (congrArg Prod.fst r)
    omega

/-! ## The sites -/

/-- The site in the column c at height y and depth z. -/
def site (c y z : ℕ) : Axis → ℤ := fun a =>
  if a = 1 then (c:ℤ) else if a = 2 then (y:ℤ) else if a = 3 then (z:ℤ) else 0

theorem site_right (c y z n : ℕ) : site c y z + n • unit 1 = site (c+n) y z := by
  funext a
  rw [Pi.add_apply,WilsonStaircase.unit_steps]
  by_cases h : a = 1 <;> simp [site,h]

theorem site_up (c y z n : ℕ) : site c y z + n • unit 2 = site c (y+n) z := by
  funext a
  rw [Pi.add_apply,WilsonStaircase.unit_steps]
  by_cases h : a = 1
  · simp [site,h,axis21.symm]
  by_cases k : a = 2 <;> simp [site,h,k,axis21]

theorem site_spot (c y : ℕ) : site c y 0 = WilsonStaircase.spot c y := by
  funext a
  simp [site,WilsonStaircase.spot]

theorem site_flat (c y : ℕ) : site c y 0 0 = 0 := by rw [site_spot,WilsonStaircase.spot_time]

/-! ## The holonomy -/

section
variable {G : Type} [Group G]

theorem hol_lift (a : Axis) (p : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    hol (lift a p n) x = path a p n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lift,hol_append,ih,path]
    simp [hol]

theorem hol_drop (a : Axis) (p : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    hol (drop a p n) x = (path a p n x)⁻¹ := by
  induction n with
  | zero => simp [drop,hol,path]
  | succ n ih =>
    rw [drop,hol,ih,path]
    simp

/-- From height and depth 0 first to the depth z, then to the height y. -/
def rope (c y z : ℕ) (x : Cell → G) : G := path 3 (site c 0 0) z x * path 2 (site c 0 z) y x

theorem rope_zero (c : ℕ) (x : Cell → G) : rope c 0 0 x = 1 := by simp [rope,path]

/-- A link along the columns, seen from height and depth 0. -/
def rung (c y z : ℕ) (x : Cell → G) : G := rope c y z x * x (site c y z,1) * (rope (c+1) y z x)⁻¹

/-- The product of the first n links along the columns. -/
def track (y z : ℕ → ℕ) : ℕ → (Cell → G) → G
  | 0, _ => 1
  | n+1, x => track y z n x * rung n (y n) (z n) x

/-- A piece of constant height and depth over the columns a, …, a+n. -/
def slab (a n y z : ℕ) (x : Cell → G) : G :=
  rope a y z x * path 1 (site a y z) n x * (rope (a+n) y z x)⁻¹

theorem track_piece {y z : ℕ → ℕ} {a s t : ℕ} (n : ℕ)
    (k : ∀ c, a ≤ c → c < a+n → y c = s ∧ z c = t) (x : Cell → G) :
    track y z (a+n) x = track y z a x * slab a n s t x := by
  induction n with
  | zero => simp [slab,path]
  | succ n ih =>
    obtain ⟨k1,k2⟩ := k (a+n) (by omega) (by omega)
    rw [← add_assoc,track,ih fun c l r => k c l (by omega),k1,k2,rung,slab,slab,path,site_right]
    simp only [← add_assoc]
    group

/-- The rectangle between two heights at the same depth. -/
theorem slab_down (a n y z : ℕ) (x : Cell → G) :
    slab a n y z x = path 3 (site a 0 0) z x * loop 2 1 (site a 0 z) n y x *
      (path 3 (site a 0 0) z x)⁻¹ * slab a n 0 z x := by
  rw [slab,slab,loop,site_up,site_right,zero_add]
  simp only [rope,path]
  group

theorem slab_flat (a n : ℕ) (x : Cell → G) : slab a n 0 0 x = path 1 (site a 0 0) n x := by
  simp [slab,rope_zero]

theorem slab_empty (a y z : ℕ) (x : Cell → G) : slab a 0 y z x = 1 := by
  simp [slab,path]

/-- A route of constant height and depth. -/
theorem track_const (s t n : ℕ) (x : Cell → G) :
    track (fun _ => s) (fun _ => t) n x = slab 0 n s t x := by
  have h := track_piece (y := fun _ => s) (z := fun _ => t) (a := 0) n (fun _ _ _ => ⟨rfl,rfl⟩) x
  rw [zero_add] at h
  rw [h]
  simp [track]

/-- At depth 0 the route is a staircase in a plane. -/
theorem track_stair (y : ℕ → ℕ) (n : ℕ) (x : Cell → G) :
    track y (fun _ => 0) n x = WilsonStaircase.track y n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [track,WilsonStaircase.track,ih,rung,WilsonStaircase.rung]
    simp only [rope,WilsonStaircase.rise,WilsonStaircase.across,site_spot,path,one_mul]

end

end
end Theory.WilsonRoutes
