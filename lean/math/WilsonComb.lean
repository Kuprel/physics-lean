import math.WilsonFrobenius
import math.WilsonMoves

/-!
# A frame made of ordered products

`comb x v` is the ordered product of the links on a fixed path from the origin to the site v.
The path runs along axis 1, then 2, then 3, and then along the time axis. The links on these
paths form a tree, and `fix x` is the configuration x in the gauge in which the links of the tree
are trivial.

* A change of gauge acts on `comb x v` at the two ends of the path (`comb_regauge`).
* `comb x` depends only on the links of the tree (`comb_tree`).
* Every link of `fix x` is as close to the identity as finitely many plaquettes of x are, up to a
  constant which depends only on the link (`fix_small`).
-/

set_option autoImplicit false

namespace Theory.WilsonComb
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonFrobenius
open scoped Matrix.Norms.Frobenius Matrix
noncomputable section

/-! ## Ordered products along the integers -/

theorem two_sided {p : ℤ → Prop} (h0 : p 0) (h : ∀ n, p n ↔ p (n+1)) (n : ℤ) : p n := by
  refine Int.induction_on n h0 (fun i ih => (h i).mp ih) fun i ih => ?_
  exact (h (-i-1)).mpr (by rwa [sub_add_cancel])

section
variable {G : Type} [Group G]

def ahead (f : ℤ → G) : ℕ → G
  | 0 => 1
  | n+1 => ahead f n * f n

def behind (f : ℤ → G) : ℕ → G
  | 0 => 1
  | n+1 => behind f n * (f (Int.negSucc n))⁻¹

/-- The ordered product of f from 0 to n. -/
def walk (f : ℤ → G) : ℤ → G
  | Int.ofNat n => ahead f n
  | Int.negSucc n => behind f (n+1)

theorem walk_zero (f : ℤ → G) : walk f 0 = 1 := rfl

theorem walk_succ (f : ℤ → G) (n : ℤ) : walk f (n+1) = walk f n * f n := by
  rcases n with n | n
  · rfl
  rcases n with - | n
  · change (1 : G) = 1 * (f (Int.negSucc 0))⁻¹ * f (Int.negSucc 0)
    group
  change behind f (n+1) = behind f (n+1) * (f (Int.negSucc (n+1)))⁻¹ * f (Int.negSucc (n+1))
  group

theorem walk_gauge (h f : ℤ → G) (n : ℤ) :
    walk (fun n => h n * f n * (h (n+1))⁻¹) n = h 0 * walk f n * (h n)⁻¹ := by
  refine two_sided (p := fun n => walk (fun n => h n * f n * (h (n+1))⁻¹) n =
    h 0 * walk f n * (h n)⁻¹) (by simp [walk_zero]) (fun n => ?_) n
  have e : h 0 * (walk f n * f n) * (h (n+1))⁻¹ =
      h 0 * walk f n * (h n)⁻¹ * (h n * f n * (h (n+1))⁻¹) := by group
  rw [walk_succ,walk_succ,e,mul_left_inj]

end

/-! ## Words in the links -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype N]
  [DecidableEq N] (R : Colour G N)

/-- A group element which depends continuously on finitely many links that satisfy T, with a
Lipschitz bound in the matrix norm. -/
structure Word (T : Cell → Prop) (F : (Cell → G) → G) : Prop where
  cont : Continuous F
  uses : ∃ s : Finset Cell, (∀ e ∈ s, T e) ∧ ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y
  tame : ∃ (s : Finset Cell) (C : ℝ), (∀ e ∈ s, T e) ∧ 0 ≤ C ∧ ∀ x y,
    ‖R.ρ (F x) - R.ρ (F y)‖ ≤ C * ∑ e ∈ s, ‖R.ρ (x e) - R.ρ (y e)‖

variable {R} {T : Cell → Prop} {F E : (Cell → G) → G}

omit [IsTopologicalGroup G] in
theorem Word.one : Word R T fun _ : Cell → G => (1 : G) where
  cont := continuous_const
  uses := ⟨∅,by simp,fun _ _ _ => rfl⟩
  tame := ⟨∅,0,by simp,le_rfl,by simp⟩

omit [IsTopologicalGroup G] in
theorem Word.link {e : Cell} (h : T e) : Word R T fun x : Cell → G => x e where
  cont := continuous_apply e
  uses := ⟨{e},by simpa using h,fun x y k => k e (by simp)⟩
  tame := ⟨{e},1,by simpa using h,zero_le_one,by simp⟩

theorem Word.inv (h : Word R T F) : Word R T fun x => (F x)⁻¹ where
  cont := h.cont.inv
  uses := by
    obtain ⟨s,hs,k⟩ := h.uses
    exact ⟨s,hs,fun x y q => congrArg (·⁻¹) (k x y q)⟩
  tame := by
    obtain ⟨s,C,hs,hC,k⟩ := h.tame
    exact ⟨s,C,hs,hC,fun x y => (norm_inv_sub R _ _).trans_le (k x y)⟩

theorem Word.mul (h : Word R T F) (h' : Word R T E) : Word R T fun x => F x * E x where
  cont := h.cont.mul h'.cont
  uses := by
    classical
    obtain ⟨s,hs,k⟩ := h.uses
    obtain ⟨t,ht,l⟩ := h'.uses
    exact ⟨s ∪ t,fun e he => (Finset.mem_union.mp he).elim (hs e) (ht e),fun x y q =>
      congrArg₂ (· * ·) (k x y fun e he => q e (Finset.mem_union_left _ he))
        (l x y fun e he => q e (Finset.mem_union_right _ he))⟩
  tame := by
    classical
    obtain ⟨s,C,hs,hC,k⟩ := h.tame
    obtain ⟨t,D,ht,hD,l⟩ := h'.tame
    refine ⟨s ∪ t,C + D,fun e he => (Finset.mem_union.mp he).elim (hs e) (ht e),
      add_nonneg hC hD,fun x y => (norm_mul_sub R _ _ _ _).trans ?_⟩
    rw [add_mul]
    refine add_le_add ((k x y).trans (mul_le_mul_of_nonneg_left ?_ hC))
      ((l x y).trans (mul_le_mul_of_nonneg_left ?_ hD))
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ => norm_nonneg _
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun _ _ _ => norm_nonneg _

omit [IsTopologicalGroup G] in
theorem Word.mono {T' : Cell → Prop} (h : Word R T F) (k : ∀ e, T e → T' e) : Word R T' F where
  cont := h.cont
  uses := by
    obtain ⟨s,hs,l⟩ := h.uses
    exact ⟨s,fun e he => k e (hs e he),l⟩
  tame := by
    obtain ⟨s,C,hs,l⟩ := h.tame
    exact ⟨s,C,fun e he => k e (hs e he),l⟩

theorem Word.walk {f : (Cell → G) → ℤ → G} (h : ∀ n, Word R T fun x => f x n) (n : ℤ) :
    Word R T fun x => walk (f x) n := by
  refine two_sided (p := fun n => Word R T fun x => WilsonComb.walk (f x) n) Word.one
    (fun n => ⟨fun k => ?_,fun k => ?_⟩) n
  · simpa only [walk_succ] using k.mul (h n)
  simpa only [walk_succ,mul_inv_cancel_right] using k.mul (h n).inv

theorem Word.face (p : (Axis → ℤ) × Plane) :
    Word R (fun _ => True) ((grid unit).face (G := G) p) := by
  unfold Sides.face
  exact (Word.link trivial).mul ((Word.link trivial).mul
    ((Word.link trivial).inv.mul (Word.link trivial).inv))

end

/-! ## The comb -/

section
variable {G : Type} [Group G]

/-- The ordered product of the links from the origin to v, along the axes 1, 2, 3 and 0. -/
def comb (x : Cell → G) (v : Axis → ℤ) : G :=
  walk (fun n => x (![0,n,0,0],1)) (v 1) * walk (fun n => x (![0,v 1,n,0],2)) (v 2) *
    walk (fun n => x (![0,v 1,v 2,n],3)) (v 3) * walk (fun n => x (![n,v 1,v 2,v 3],0)) (v 0)

/-- The configuration in the gauge of the comb. -/
def fix (x : Cell → G) : Cell → G := regauge (comb x) x

theorem fix_apply (x : Cell → G) (e : Cell) :
    fix x e = comb x e.1 * x e * (comb x (e.1 + unit e.2))⁻¹ := rfl

/-- The links on the paths of the comb. -/
def Tree (e : Cell) : Prop := e.2 = 0 ∨ (e.2 = 3 ∧ e.1 0 = 0) ∨
  (e.2 = 2 ∧ e.1 0 = 0 ∧ e.1 3 = 0) ∨ (e.2 = 1 ∧ e.1 0 = 0 ∧ e.1 3 = 0 ∧ e.1 2 = 0)

theorem site_eq (v : Axis → ℤ) : ![v 0,v 1,v 2,v 3] = v := by
  funext a
  fin_cases a <;> rfl

theorem step0 (a b c d : ℤ) : (![a,b,c,d] : Axis → ℤ) + unit 0 = ![a+1,b,c,d] := by
  funext k
  fin_cases k <;> simp [unit]

theorem step1 (a b c d : ℤ) : (![a,b,c,d] : Axis → ℤ) + unit 1 = ![a,b+1,c,d] := by
  funext k
  fin_cases k <;> simp [unit]

theorem step2 (a b c d : ℤ) : (![a,b,c,d] : Axis → ℤ) + unit 2 = ![a,b,c+1,d] := by
  funext k
  fin_cases k <;> simp [unit] <;> first | rfl | decide

theorem step3 (a b c d : ℤ) : (![a,b,c,d] : Axis → ℤ) + unit 3 = ![a,b,c,d+1] := by
  funext k
  fin_cases k <;> simp [unit] <;> first | rfl | decide

theorem comb_vec (x : Cell → G) (a b c d : ℤ) : comb x ![a,b,c,d] =
    walk (fun n => x (![0,n,0,0],1)) b * walk (fun n => x (![0,b,n,0],2)) c *
      walk (fun n => x (![0,b,c,n],3)) d * walk (fun n => x (![n,b,c,d],0)) a := rfl

theorem comb_zero (x : Cell → G) : comb x 0 = 1 := by
  have z : (0 : Axis → ℤ) = ![0,0,0,0] := by
    funext k
    fin_cases k <;> rfl
  rw [z,comb_vec]
  simp [walk_zero]

/-- The comb depends only on the links of the tree. -/
theorem comb_tree {x y : Cell → G} (h : ∀ e, Tree e → x e = y e) : comb x = comb y := by
  funext v
  unfold comb
  congr 1
  · congr 1
    · congr 1
      · exact congrArg (walk · _) (funext fun n => h _ (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))))
      exact congrArg (walk · _) (funext fun n => h _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
    exact congrArg (walk · _) (funext fun n => h _ (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  exact congrArg (walk · _) (funext fun n => h _ (Or.inl rfl))

theorem comb_regauge (h : (Axis → ℤ) → G) (x : Cell → G) (v : Axis → ℤ) :
    comb (regauge h x) v = h 0 * comb x v * (h v)⁻¹ := by
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, v = ![a,b,c,d] := ⟨_,_,_,_,(site_eq v).symm⟩
  have z : (0 : Axis → ℤ) = ![0,0,0,0] := by
    funext k
    fin_cases k <;> rfl
  rw [comb_vec,comb_vec,z]
  simp only [regauge_apply,step0,step1,step2,step3]
  rw [walk_gauge (fun n => h ![0,n,0,0]) (fun n => x (![0,n,0,0],1)),
    walk_gauge (fun n => h ![0,b,n,0]) (fun n => x (![0,b,n,0],2)),
    walk_gauge (fun n => h ![0,b,c,n]) (fun n => x (![0,b,c,n],3)),
    walk_gauge (fun n => h ![n,b,c,d]) (fun n => x (![n,b,c,d],0))]
  group

/-- A change of gauge acts on the fixed configuration by one group element. -/
theorem fix_regauge (h : (Axis → ℤ) → G) (x : Cell → G) :
    fix (regauge h x) = regauge (fun _ => h 0) (fix x) := by
  funext e
  simp only [fix_apply,regauge_apply,comb_regauge]
  group

/-- The links of the tree are trivial after the gauge is fixed. -/
theorem fix_tree (x : Cell → G) {e : Cell} (h : Tree e) : fix x e = 1 := by
  have k : comb x (e.1 + unit e.2) = comb x e.1 * x e := by
    obtain ⟨v,i⟩ := e
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, v = ![a,b,c,d] := ⟨_,_,_,_,(site_eq v).symm⟩
    rcases h with rfl | ⟨rfl,h0⟩ | ⟨rfl,h0,h3⟩ | ⟨rfl,h0,h3,h2⟩
    · change comb x (![a,b,c,d] + unit 0) = _
      rw [step0,comb_vec,comb_vec,walk_succ,← mul_assoc]
    · obtain rfl : a = 0 := h0
      change comb x (![0,b,c,d] + unit 3) = _
      rw [step3,comb_vec,comb_vec,walk_succ,walk_zero,walk_zero,mul_one,mul_one,← mul_assoc]
    · obtain rfl : a = 0 := h0
      obtain rfl : d = 0 := h3
      change comb x (![0,b,c,0] + unit 2) = _
      rw [step2,comb_vec,comb_vec,walk_succ]
      simp only [walk_zero,mul_one,mul_assoc]
    · obtain rfl : a = 0 := h0
      obtain rfl : d = 0 := h3
      obtain rfl : c = 0 := h2
      change comb x (![0,b,0,0] + unit 1) = _
      rw [step1,comb_vec,comb_vec,walk_succ]
      simp only [walk_zero,mul_one]
  rw [fix_apply,k]
  group

theorem face_fix (p : (Axis → ℤ) × Plane) (x : Cell → G) :
    (grid unit).face p (fix x) = comb x p.1 * (grid unit).face p x * (comb x p.1)⁻¹ :=
  face_regauge p _ x

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype N]
  [DecidableEq N] {R : Colour G N}

/-- Spatial links at time 0. -/
def Base (e : Cell) : Prop := e.1 0 = 0 ∧ e.2 ≠ 0

theorem comb_word (v : Axis → ℤ) : Word R (fun _ => True) fun x : Cell → G => comb x v :=
  (((Word.walk (fun _ => Word.link trivial) _).mul (Word.walk (fun _ => Word.link trivial) _)).mul
    (Word.walk (fun _ => Word.link trivial) _)).mul (Word.walk (fun _ => Word.link trivial) _)

/-- At time 0 the comb uses only spatial links at time 0. -/
theorem comb_base {v : Axis → ℤ} (h : v 0 = 0) : Word R Base fun x : Cell → G => comb x v := by
  have e : (fun x : Cell → G => comb x v) = fun x => walk (fun n => x (![0,n,0,0],1)) (v 1) *
      walk (fun n => x (![0,v 1,n,0],2)) (v 2) * walk (fun n => x (![0,v 1,v 2,n],3)) (v 3) := by
    funext x
    rw [comb,h,walk_zero,mul_one]
  rw [e]
  have a : (1 : Axis) ≠ 0 := by decide
  have b : (2 : Axis) ≠ 0 := by decide
  have c : (3 : Axis) ≠ 0 := by decide
  exact ((Word.walk (fun _ => Word.link ⟨rfl,a⟩) _).mul
    (Word.walk (fun _ => Word.link ⟨rfl,b⟩) _)).mul (Word.walk (fun _ => Word.link ⟨rfl,c⟩) _)

theorem fix_word (e : Cell) : Word R (fun _ => True) fun x : Cell → G => fix x e :=
  ((comb_word _).mul (Word.link trivial)).mul (comb_word _).inv

theorem fix_base {e : Cell} (h : Base e) : Word R Base fun x : Cell → G => fix x e :=
  ((comb_base h.1).mul (Word.link h)).mul
    (comb_base (by
      change (e.1 + unit e.2) 0 = 0
      rw [Pi.add_apply,h.1,unit,Pi.single_eq_of_ne h.2.symm,add_zero])).inv

/-! ## Links of the fixed configuration -/

variable (R)

/-- The sum of the distances of finitely many plaquettes from the identity. -/
def rough (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) : ℝ :=
  ∑ p ∈ B, ‖R.ρ ((grid unit).face p x) - 1‖

omit [IsTopologicalGroup G] in
theorem rough_nonneg (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) : 0 ≤ rough R B x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [IsTopologicalGroup G] in
theorem rough_mono {B B' : Finset ((Axis → ℤ) × Plane)} (h : B ⊆ B') (x : Cell → G) :
    rough R B x ≤ rough R B' x :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => norm_nonneg _

omit [IsTopologicalGroup G] in
theorem rough_regauge (B : Finset ((Axis → ℤ) × Plane)) (h : (Axis → ℤ) → G) (x : Cell → G) :
    rough R B (regauge h x) = rough R B x := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : R.ρ (h p.1 * (grid unit).face p x * (h p.1)⁻¹) - 1 =
      R.ρ (h p.1) * (R.ρ ((grid unit).face p x) - 1) * R.ρ (h p.1)⁻¹ := by
    rw [mul_sub,sub_mul,mul_one,← map_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]
  rw [face_regauge,e,norm_right,norm_left]

/-- In every configuration with trivial tree, the link e is controlled by plaquettes. -/
def Small (e : Cell) : Prop := ∃ (B : Finset ((Axis → ℤ) × Plane)) (C : ℝ), 0 ≤ C ∧
  ∀ y : Cell → G, (∀ e, Tree e → y e = 1) → ‖R.ρ (y e) - 1‖ ≤ C * rough R B y

variable {R}

omit [IsTopologicalGroup G] in
theorem Small.tree {e : Cell} (h : Tree e) : Small R e :=
  ⟨∅,0,le_rfl,fun y k => by rw [k e h,map_one,sub_self,norm_zero,zero_mul]⟩

omit [IsTopologicalGroup G] in
theorem Small.step {e i : Cell} (h : Small R e) (p : (Axis → ℤ) × Plane)
    (k : ∀ y : Cell → G, (∀ e, Tree e → y e = 1) →
      ‖R.ρ (y i) - R.ρ (y e)‖ ≤ ‖R.ρ ((grid unit).face p y) - 1‖) : Small R i := by
  classical
  obtain ⟨B,C,hC,l⟩ := h
  refine ⟨insert p B,C + 1,by positivity,fun y ty => ?_⟩
  have a := l y ty
  have b := k y ty
  have c := norm_add_le (R.ρ (y i) - R.ρ (y e)) (R.ρ (y e) - 1)
  rw [sub_add_sub_cancel] at c
  have d := mul_le_mul_of_nonneg_left (rough_mono R (Finset.subset_insert p B) y) hC
  have e : ‖R.ρ ((grid unit).face p y) - 1‖ ≤ rough R (insert p B) y :=
    Finset.single_le_sum (f := fun p => ‖R.ρ ((grid unit).face p y) - 1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_insert_self p B)
  linarith only [a,b,c,d,e]

omit [IsTopologicalGroup G] in
/-- Two links joined by a plaquette whose other two links are trivial. -/
theorem Small.across {v : Axis → ℤ} {i j : Axis} (hij : i < j)
    (h : ∀ y : Cell → G, (∀ e, Tree e → y e = 1) → y (v,j) = 1 ∧ y (v + unit i,j) = 1) :
    Small R (v,i) ↔ Small R (v + unit j,i) := by
  have k (y : Cell → G) (ty : ∀ e, Tree e → y e = 1) :
      ‖R.ρ ((grid unit).face (v,⟨(i,j),hij⟩) y) - 1‖ =
        ‖R.ρ (y (v,i)) - R.ρ (y (v + unit j,i))‖ := by
    have e : (grid unit).face (v,⟨(i,j),hij⟩) y = y (v,i) * (y (v + unit j,i))⁻¹ := by
      simp only [Sides.face,grid,(h y ty).1,(h y ty).2]
      group
    rw [e,norm_ratio]
  exact ⟨fun s => s.step (v,⟨(i,j),hij⟩) fun y ty => by rw [k y ty,norm_sub_rev],
    fun s => s.step (v,⟨(i,j),hij⟩) fun y ty => by rw [k y ty]⟩

omit [IsTopologicalGroup G] in
theorem Small.time {v : Axis → ℤ} {j : Axis} (hj : 0 < j) :
    Small R (v,j) ↔ Small R (v + unit 0,j) := by
  have k (y : Cell → G) (ty : ∀ e, Tree e → y e = 1) :
      ‖R.ρ ((grid unit).face (v,⟨(0,j),hj⟩) y) - 1‖ =
        ‖R.ρ (y (v + unit 0,j)) - R.ρ (y (v,j))‖ := by
    have e : (grid unit).face (v,⟨(0,j),hj⟩) y = y (v + unit 0,j) * (y (v,j))⁻¹ := by
      simp only [Sides.face,grid,ty (v,0) (Or.inl rfl),ty (v + unit j,0) (Or.inl rfl)]
      group
    rw [e,norm_ratio]
  exact ⟨fun s => s.step (v,⟨(0,j),hj⟩) fun y ty => by rw [k y ty],
    fun s => s.step (v,⟨(0,j),hj⟩) fun y ty => by rw [k y ty,norm_sub_rev]⟩

omit [IsTopologicalGroup G] in
theorem small (e : Cell) : Small R e := by
  obtain ⟨v,i⟩ := e
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, v = ![a,b,c,d] := ⟨_,_,_,_,(site_eq v).symm⟩
  by_cases i0 : i = 0
  · exact Small.tree (Or.inl i0)
  have pos : 0 < i := Fin.pos_of_ne_zero i0
  refine two_sided (p := fun a => Small R (![a,b,c,d],i)) ?_
    (fun a => by rw [Small.time pos,step0]) a
  by_cases i3 : i = 3
  · exact Small.tree (Or.inr (Or.inl ⟨i3,rfl⟩))
  have lt : i < 3 := lt_of_le_of_ne (Fin.le_last i) i3
  refine two_sided (p := fun d => Small R (![0,b,c,d],i)) ?_ (fun d => ?_) d
  · by_cases i2 : i = 2
    · exact Small.tree (Or.inr (Or.inr (Or.inl ⟨i2,rfl,rfl⟩)))
    have one : ∀ i : Axis, i ≠ 0 → i ≠ 2 → i ≠ 3 → i = 1 := by decide
    obtain rfl := one i i0 i2 i3
    refine two_sided (p := fun c => Small R (![0,b,c,0],1)) ?_ (fun c => ?_) c
    · exact Small.tree (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)))
    rw [Small.across (j := 2) (by decide) fun y ty =>
      ⟨ty _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))),
      ty _ (Or.inr (Or.inr (Or.inl ⟨rfl,by rw [step1]; rfl,by rw [step1]; rfl⟩)))⟩,step2]
  rw [Small.across lt fun y ty => ⟨ty _ (Or.inr (Or.inl ⟨rfl,rfl⟩)),
    ty _ (Or.inr (Or.inl ⟨rfl,by simp [unit,Ne.symm i0]⟩))⟩,step3]

omit [IsTopologicalGroup G] in
/-- **After the gauge is fixed, a link is close to the identity when finitely many plaquettes
are.** -/
theorem fix_small (e : Cell) : ∃ (B : Finset ((Axis → ℤ) × Plane)) (C : ℝ), 0 ≤ C ∧
    ∀ x : Cell → G, ‖R.ρ (fix x e) - 1‖ ≤ C * rough R B x := by
  obtain ⟨B,C,hC,h⟩ := small (R := R) e
  refine ⟨B,C,hC,fun x => (h (fix x) fun e he => fix_tree x he).trans_eq ?_⟩
  rw [fix,rough_regauge]

end

end
end Theory.WilsonComb
