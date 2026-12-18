import math.WilsonPower

/-!
# A positive two by two matrix of kernels for the full Euclidean Laplacian
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes WilsonRadial WilsonForms WilsonForms.Combo
open scoped ContDiff

variable {t i j : Index} {F : V → ℝ} {P : Index → V → ℝ} {r s : ℝ} {x : V}

def box (F : V → ℝ) (x : V) := ∑ i, D i (D i F) x

theorem box_eq (t : Index) (F : V → ℝ) (x : V) :
    box F x = L t F x + D t (D t F) x :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm

theorem Regular.box (h : Regular t F) : Regular t (WilsonLaplace.box F) :=
  fun _ p => ContDiffAt.sum fun i _ => (h.d i |>.d i) _ p

theorem box_square (h : Regular t F) (p : x ∈ above t) :
    (∑ i, ∑ j, D i (D i (D j (D j F))) x) = box (box F) x := by
  apply Finset.sum_congr rfl
  intro i _
  have u : D i (box F) =ᶠ[𝓝 x] fun y => ∑ j, D i (D j (D j F)) y := by
    filter_upwards [(up_open t).eventually_mem p] with y b
    exact d_sum i Finset.univ (B:=fun j => D j (D j F)) (fun j _ => (h.d j |>.d j) _ b)
  rw [d_same u]
  exact (d_sum i Finset.univ (B:=fun j => D i (D j (D j F)))
    (fun j _ => ((h.d j |>.d j).d i) _ p)).symm

theorem twice_all (p : 0 < r) (q : 0 < s) (h : Regular t F) (i j : Index) :
    derived t F (twice i,onRay t r p) (twice j,onRay t s q) =
      D i (D i (D j (D j F))) (spine t (r+s)) := by
  by_cases a : i = t
  · subst i
    simp only [derived,kernel,joint,lifted,twice,Option.map_some,op,mirror_axis]
    have e : D j (D t (D j F)) =ᶠ[𝓝 (spine t (r+s))] D t (D j (D j F)) :=
      ((up_open t).eventually_mem (spine_above t (add_pos p q))).mono fun y b =>
        d_swap (h.d j y b) j t
    exact d_same e t
  exact twice_twice p q h (side_iff.mpr a) j

abbrev Ray := Set.Ioi (0:ℝ)

def bare (t : Index) (r : Ray) : Combo (Marks × above t) :=
  atom ((((),none),none),onRay t r.val r.property)

def lap (t : Index) (r : Ray) : Combo (Marks × above t) :=
  (WilsonJet.finite Finset.univ (fun i => atom (twice i,onRay t r.val r.property))
    (bare t r)).choose

theorem lap_sum (t : Index) (r : Ray) (K : Marks × above t → Marks × above t → ℝ)
    (v : Combo (Marks × above t)) :
    pair K (lap t r) v = ∑ i, pair K (atom (twice i,onRay t r.val r.property)) v ∧
    pair K v (lap t r) = ∑ i, pair K v (atom (twice i,onRay t r.val r.property)) :=
  (WilsonJet.finite Finset.univ (fun i => atom (twice i,onRay t r.val r.property))
    (bare t r)).choose_spec K v

theorem ray_joint (a b : Ray) (t : Index) :
    mirror t (onRay t a.val a.property).val + (onRay t b.val b.property).val =
      spine t (a.val+b.val) :=
  joint (show 0 < a.val from a.property) (show 0 < b.val from b.property) t

theorem bare_bare (t : Index) (F : V → ℝ) (a b : Ray) :
    pair (derived t F) (bare t a) (bare t b) = value t F (a.val+b.val) := by
  simp only [bare,atom_pair,derived,kernel,ray_joint a b,lifted,Option.map_none,op,value]

theorem bare_lap (t : Index) (F : V → ℝ) (a b : Ray) :
    pair (derived t F) (bare t a) (lap t b) = value t (box F) (a.val+b.val) := by
  rw [(lap_sum _ _ _ _).2]
  simp only [bare,atom_pair,derived,kernel,ray_joint a b,lifted,twice,Option.map_none,
    op,value,box,D]

theorem lap_bare (t : Index) (F : V → ℝ) (a b : Ray) :
    pair (derived t F) (lap t a) (bare t b) = value t (box F) (a.val+b.val) := by
  rw [(lap_sum _ _ _ _).1,value,box]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = t
  · subst i
    simp only [bare,atom_pair,derived,kernel,ray_joint a b,lifted,twice,Option.map_some,
      op,mirror_axis,D]
  simp only [bare,atom_pair,derived,kernel,ray_joint a b,lifted,twice,Option.map_some,
    op,mirror_side (side_iff.mpr h),neg_twice]

theorem lap_lap (h : Regular t F) (a b : Ray) :
    pair (derived t F) (lap t a) (lap t b) =
      value t (box (box F)) (a.val+b.val) := by
  rw [(lap_sum _ _ _ _).1,value,← box_square h (spine_above t (add_pos a.property b.property))]
  apply Finset.sum_congr rfl
  intro i _
  rw [(lap_sum _ _ _ _).2]
  simp only [atom_pair,twice_all a.property b.property h]

def matrix (t : Index) (F : V → ℝ) (x y : Bool × Ray) :=
  value t (if x.1 then box (if y.1 then box F else F) else (if y.1 then box F else F))
    (x.2.val+y.2.val)

theorem matrix_symm (t : Index) (F : V → ℝ) (x y : Bool × Ray) :
    matrix t F x y = matrix t F y x := by
  unfold matrix
  rw [add_comm]
  cases x.1 <;> cases y.1 <;> rfl

theorem matrix_pos (h : Regular t F) (p : PositiveTime t F) : Positive (matrix t F) := by
  let f (x : Bool × Ray) := if x.1 then lap t x.2 else bare t x.2
  have e : matrix t F = fun x y => pair (derived t F) (f x) (f y) := by
    funext x y
    rcases x with ⟨_|_,a⟩ <;> rcases y with ⟨_|_,b⟩ <;>
      simp only [matrix,f,Bool.false_eq_true,ite_false,ite_true,bare_bare,bare_lap,lap_bare,lap_lap h]
  rw [e]
  exact (derived_pos h p).pull f


theorem box_pos (h : Balance t F P) (a : PositiveTime t F)
    (m : AntitoneOn (value t F) (Ioi 0)) (p : 0 < r) : 0 ≤ value t (box F) r := by
  rw [value,box_eq t,← neg_le_iff_add_nonneg]
  have k := Profile.sharp _ (certified h a m) p
  change -L t F _ ≤ D t (D t F) _ at k
  linarith only [k]

theorem box_two_pos (h : Regular t F) (a : PositiveTime t F) (p : 0 < r) :
    0 ≤ value t (box (box F)) r := by
  let x : Ray := ⟨r/2,half_pos p⟩
  have u := matrix_pos h a (atom (true,x))
  simpa only [atom_pair,matrix,ite_true,x,add_halves] using u

theorem change_square (h : Regular t F) (a : PositiveTime t F) (p : 0 < r) (q : r ≤ s) :
    (value t (box F) r - value t (box F) s)^2 ≤
      (value t F r - 2*value t F s + value t F (2*s-r)) * value t (box (box F)) r := by
  let x : Ray := ⟨r/2,half_pos p⟩
  let y : Ray := ⟨s-r/2,mem_Ioi.mpr (by linarith)⟩
  have u := pair_bound _ (matrix_symm t F) (matrix_pos h a)
    (sub (atom (false,x)) 1 (atom (false,y))) (atom (true,x))
  simp only [left,right,atom_pair,matrix,Bool.false_eq_true,ite_false,ite_true,x,y,one_mul,
    add_halves,show r/2+(s-r/2) = s by ring,
    show s-r/2+r/2 = s by ring,show s-r/2+(s-r/2) = 2*s-r by ring] at u
  linarith only [u]

theorem box_low (h : Balance t F P) (a : PositiveTime t F)
    (m : AntitoneOn (value t F) (Ioi 0)) (p : 0 < r) {ε : ℝ} (u : 0 < ε) :
    ∃ s, r ≤ s ∧ value t (box F) s < ε := by
  let A := profile h a m
  obtain ⟨w,hw⟩ := exists_gt (A.X r / ε)
  rw [div_lt_iff₀ u] at hw
  have b : 0 ≤ A.X r := A.x_pos r p
  have c := pos_of_mul_pos_left (b.trans_lt hw) u.le
  have d : r < r+w := by linarith
  let W := A.W
  have g (s : ℝ) (q : s ∈ Icc r (r+w)) : HasDerivAt A.X (-W s) s := A.x_deriv s (p.trans_le q.1)
  obtain ⟨s,q,e⟩ := exists_hasDerivAt_eq_slope A.X (fun s => -W s) d
    (fun s q => (g s q).continuousAt.continuousWithinAt)
    (fun s q => g s (Ioo_subset_Icc_self q))
  rw [add_sub_cancel_left,eq_div_iff c.ne'] at e
  refine ⟨s,q.1.le,lt_of_le_of_lt ?_ (show W s < ε from ?_)⟩
  · rw [value,box_eq t]
    have v := A.k_pos (p.trans q.1)
    exact add_le_of_nonpos_left (neg_nonneg.mp v)
  apply lt_of_mul_lt_mul_left _ c.le
  linarith only [e,hw,A.x_pos _ (p.trans d)]


/-- Subtract the full plateau by translating only the undifferentiated
field. Its overlap with the Laplacian can be made arbitrarily small. -/
theorem centered_gram (h : Balance t F P) (a : PositiveTime t F)
    (m : AntitoneOn (value t F) (Ioi 0)) {b : ℝ}
    (l : Tendsto (value t F) atTop (𝓝 b)) (p : 0 < r) :
    value t (box F) r ^ 2 ≤ (value t F r - b) * value t (box (box F)) r := by
  let C := (value t F r - b) * value t (box (box F)) r
  have j : value t (box F) r ≤ Real.sqrt C := by
    by_contra! v
    obtain ⟨s,q,g⟩ := box_low h a m p (sub_pos.mpr v)
    have u : b ≤ value t F s := by
      apply le_of_tendsto l
      filter_upwards [eventually_ge_atTop s] with z e using m (p.trans_le q) ((p.trans_le q).trans_le e) e
    have i : value t F (2*s-r) ≤ value t F s :=
      m (p.trans_le q) (mem_Ioi.mpr (by linarith)) (by linarith)
    have e : (value t (box F) r - value t (box F) s)^2 ≤ C :=
      (change_square h.regular a p q).trans (mul_le_mul_of_nonneg_right
        (by linarith only [u,i]) (box_two_pos h.regular a p))
    have z := Real.le_sqrt_of_sq_le e
    linarith only [z,g]
  have c : 0 ≤ C := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (box_two_pos h.regular a p)
    apply le_of_tendsto l
    filter_upwards [eventually_ge_atTop r] with z e using m p (p.trans_le e) e
  exact (Real.le_sqrt (box_pos h a m p) c).mp j


end
end Theory.WilsonLaplace
