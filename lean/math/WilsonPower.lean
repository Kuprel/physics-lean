import math.WilsonLaplace
import math.WilsonGram

/-!
# A sixth-power estimate for a reflection-positive conserved tensor
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes WilsonRadial WilsonForms WilsonForms.Combo
open scoped ContDiff

variable {t i j : Index} {F : V → ℝ} {P : Index → V → ℝ} {r s : ℝ}

/-- Negative of reflection across the plane perpendicular to the time axis. -/
def mirror (t : Index) : V →ₗ[ℝ] V where
  toFun x := (2*x t) • axis t - x
  map_add' x y := by rw [PiLp.add_apply,mul_add,add_smul]; abel
  map_smul' a x := by
    rw [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul,mul_left_comm]

@[simp] theorem mirror_axis (t : Index) : mirror t (axis t) = axis t := by
  change (2*axis t t) • axis t - axis t = _
  rw [show axis t t = 1 by simp [axis],mul_one,two_smul,add_sub_cancel_right]

theorem mirror_side (b : i ∈ side t) : mirror t (axis i) = -axis i := by
  change (2*axis i t) • axis t - axis i = _
  simp [axis,(side_iff.mp b).symm]

@[simp] theorem mirror_spine (t : Index) (r : ℝ) : mirror t (spine t r) = spine t r := by
  rw [spine,map_smul,mirror_axis]

theorem above_add (x y : above t) : mirror t x.val + y.val ∈ above t := by
  change 0 < ((2*x.val t) • axis t - x.val + y.val) t
  rw [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    show axis t t = 1 by simp [axis]]
  linarith only [show 0 < x.val t from x.property,show 0 < y.val t from y.property]

def PositiveTime (t : Index) (F : V → ℝ) :=
  Positive (fun x y : above t => F (mirror t x.val + y.val))

abbrev Marks := (Unit × Option V) × Option V

def derived (t : Index) (F : V → ℝ) :=
  kernel (above t) (mirror t) (lifted (mirror t)
    (lifted (mirror t) (fun _ _ : Unit => F)))

theorem derived_pos (h : Regular t F) (a : PositiveTime t F) : Positive (derived t F) := by
  have p : Positive (kernel (above t) (mirror t) (fun _ _ : Unit => F)) :=
    a.pull (fun x : Unit × above t => atom x.2)
  exact lift_positive (up_open t) above_add
    (fun _ _ _ b => op_smooth _ (op_smooth _ (h _ b)))
    (lift_positive (up_open t) above_add (fun _ _ => h) p)

def clock (t : Index) : Marks := (((),some (axis t)),none)
def twice (i : Index) : Marks := (((),some (axis i)),some (axis i))

def onRay (t : Index) (r : ℝ) (p : 0 < r) : above t :=
  ⟨spine t r,spine_above t p⟩

theorem joint (p : 0 < r) (q : 0 < s) (t : Index) :
    mirror t (onRay t r p).val + (onRay t s q).val = spine t (r+s) := by
  simp [onRay,spine,add_smul]

theorem clock_clock (p : 0 < r) (q : 0 < s) (t : Index) (F : V → ℝ) :
    derived t F (clock t,onRay t r p) (clock t,onRay t s q) =
      D t (D t F) (spine t (r+s)) := by
  simp only [derived,kernel,joint,lifted,clock,Option.map_none,Option.map_some,op,mirror_axis,D]

theorem clock_twice (p : 0 < r) (q : 0 < s) (h : Regular t F) (i : Index) :
    derived t F (clock t,onRay t r p) (twice i,onRay t s q) =
      D i (D i (D t F)) (spine t (r+s)) := by
  simp only [derived,kernel,joint,lifted,clock,twice,Option.map_none,Option.map_some,op,mirror_axis]
  exact d_same (((up_open t).eventually_mem (spine_above t (add_pos p q))).mono fun y b =>
    d_swap (h y b) t i) i

theorem neg_twice (i : Index) (F : V → ℝ) :
    dir (-axis i) (dir (-axis i) F) = D i (D i F) := by
  funext x
  have k (G : V → ℝ) : dir (-axis i) G = fun y => -dir (axis i) G y := by
    funext y
    simp [dir]
  rw [k,k]
  simp [dir,D,fderiv_fun_neg]
  rfl

theorem twice_clock (p : 0 < r) (q : 0 < s) (a : i ∈ side t) (F : V → ℝ) :
    derived t F (twice i,onRay t r p) (clock t,onRay t s q) =
      D i (D i (D t F)) (spine t (r+s)) := by
  simp only [derived,kernel,joint,lifted,clock,twice,Option.map_some,op,
    mirror_side a,neg_twice]
  rfl

theorem twice_twice (p : 0 < r) (q : 0 < s) (h : Regular t F) (a : i ∈ side t) (j : Index) :
    derived t F (twice i,onRay t r p) (twice j,onRay t s q) =
      D i (D i (D j (D j F))) (spine t (r+s)) := by
  simp only [derived,kernel,joint,lifted,twice,Option.map_some,op,mirror_side a]
  have e : dir (axis j) (dir (-axis i) (dir (axis j) F)) =ᶠ[𝓝 (spine t (r+s))]
      dir (-axis i) (dir (axis j) (dir (axis j) F)) :=
    ((up_open t).eventually_mem (spine_above t (add_pos p q))).mono fun y b =>
      commute _ _ (h.d j y b)
  rw [show dir (-axis i) _ _ = dir (-axis i) (dir (-axis i) (dir (axis j) (dir (axis j) F)))
      (spine t (r+s)) from congrArg (fun A : V →L[ℝ] ℝ => A (-axis i)) e.fderiv_eq,neg_twice]
  rfl


theorem lap_square (h : Regular t F) {x : V} (p : x ∈ above t) :
    (∑ i ∈ side t, ∑ j ∈ side t, D i (D i (D j (D j F))) x) = L t (L t F) x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have u : D j (L t F) =ᶠ[𝓝 x] L t (D j F) :=
    ((up_open t).eventually_mem p).mono fun _ b => d_lap h b j
  rw [d_same u j,d_lap (h.d j) p j]
  rfl

def Column (t : Index) (r : ℝ) (p : 0 < r)
    (v : Combo (Marks × above t)) : Prop :=
  ∀ K : (Marks × above t) → (Marks × above t) → ℝ, ∀ x,
    pair K v x = -(∑ i ∈ side t, pair K (atom (twice i,onRay t r p)) x) ∧
    pair K x v = -(∑ i ∈ side t, pair K x (atom (twice i,onRay t r p)))

theorem column_exists (t : Index) (r : ℝ) (p : 0 < r) : ∃ v, Column t r p v := by
  obtain ⟨v,a⟩ := WilsonJet.finite (side t) (fun i => atom (twice i,onRay t r p))
    (atom (clock t,onRay t r p))
  exact ⟨times (-1) v,fun K x => by simp only [times_left,times_right,(a K x).1,
    (a K x).2,neg_one_mul,and_self]⟩

variable {v w : Combo (Marks × above t)}

theorem Column.square {p : 0 < r} {q : 0 < s} (a : Column t r p v) (b : Column t s q w)
    (h : Regular t F) : pair (derived t F) v w = L t (L t F) (spine t (r+s)) := by
  rw [(a _ _).1,← lap_square h (spine_above t (add_pos p q))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(b _ _).2,neg_neg]
  simp only [atom_pair,twice_twice p q h hi]


theorem Column.cross {p : 0 < r} (a : Column t r p v) (h : Balance t F P) (q : 0 < s) :
    pair (derived t F) v (atom (clock t,onRay t s q)) =
      -((r+s) * L t (L t F) (spine t (r+s))) / 9 := by
  rw [(a _ _).1,h.axis_second (add_pos p q),d_lap h.regular (spine_above t (add_pos p q))]
  have e := Finset.sum_congr (s₁:=side t) rfl fun i b => twice_clock p q b F
  simp only [atom_pair,e]
  unfold L
  ring

theorem Column.swap {p : 0 < r} (a : Column t r p v) (h : Regular t F) (q : 0 < s) :
    pair (derived t F) (atom (clock t,onRay t s q)) v =
      pair (derived t F) v (atom (clock t,onRay t s q)) := by
  rw [(a _ _).1,(a _ _).2]
  congr 1
  exact Finset.sum_congr rfl fun i b => by
    rw [atom_pair,atom_pair,twice_clock p q b,clock_twice q p h,add_comm s]

theorem time_pos (h : Regular t F) (a : PositiveTime t F) (p : 0 < r) :
    0 ≤ D t (D t F) (spine t r) := by
  have j := derived_pos h a (atom (clock t,onRay t (r/2) (half_pos p)))
  rwa [atom_pair,clock_clock,add_halves] at j

def value (t : Index) (F : V → ℝ) (r : ℝ) := F (spine t r)

theorem time_neg (h : Regular t F) (m : AntitoneOn (value t F) (Ioi 0)) (p : 0 < r) :
    0 ≤ -D t F (spine t r) := by
  apply neg_nonneg.mpr
  apply le_of_tendsto (spine_deriv h p).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with s q
  change 0 < s at q
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ s⁻¹)
    (sub_nonpos.mpr (m p (add_pos p q) (le_add_of_nonneg_right q.le)))

def profile (h : Balance t F P) (a : PositiveTime t F) (m : AntitoneOn (value t F) (Ioi 0)) :
    Profile where
  X r := -D t F (spine t r)
  W r := D t (D t F) (spine t r)
  K r := -L t F (spine t r)
  J r := L t (L t F) (spine t r)
  x_pos _ p := time_neg h.regular m p
  w_pos _ p := time_pos h.regular a p
  x_deriv _ p := (spine_deriv (h.regular.d t) p).neg
  radial _ p := by rw [mul_neg,h.axis_first p,mul_neg]
  k_deriv _ p := by
    rw [h.axis_second p,show ∀ x : ℝ, -(9*x)/9 = -x by intro x; ring]
    exact (spine_deriv h.regular.lap p).neg


theorem block_pos (h : Balance t F P) (a : PositiveTime t F)
    (m : AntitoneOn (value t F) (Ioi 0)) (p : 0 < r) :
    Positive ((profile h a m).block r) := by
  let y (s : ℝ) := r/2 + max 0 s
  have q (s : ℝ) : 0 < y s := add_pos_of_pos_of_nonneg (half_pos p) (le_max_left _ _)
  choose col hc using fun s => column_exists t (y s) (q s)
  let f : Option ℝ → Combo (Marks × above t)
    | none => atom (clock t,onRay t (r/2) (half_pos p))
    | some s => col s
  have e : (profile h a m).block r = fun i j => pair (derived t F) (f i) (f j) := by
    funext i j
    cases i <;> cases j
    · simp only [f,atom_pair,clock_clock,add_halves,Profile.block,profile]
    · rename_i s
      simp only [f,(hc s).swap h.regular,(hc s).cross h,y,
        show r/2 + max 0 s + r/2 = r+max 0 s by ring,Profile.block,profile]
    · rename_i s
      simp only [f,(hc s).cross h,y,
        show r/2 + max 0 s + r/2 = r+max 0 s by ring,Profile.block,profile]
    rename_i s z
    simp only [f,(hc s).square (hc z) h.regular,y,
      show r/2 + max 0 s + (r/2 + max 0 z) = r+max 0 s+max 0 z by ring,Profile.block,profile]
  rw [e]
  exact (derived_pos h.regular a).pull f

theorem certified (h : Balance t F P) (a : PositiveTime t F)
    (m : AntitoneOn (value t F) (Ioi 0)) : (profile h a m).Gram := by
  refine Profile.gram_of_block _ ?_ fun _ p => block_pos h a m p
  intro r p
  exact (spine_deriv h.regular.lap.lap (t:=t) (r:=r) p).continuousAt.continuousWithinAt

theorem polynomial (h : Balance t F P) (a : PositiveTime t F)
    (m : AntitoneOn (value t F) (Ioi 0)) {b : ℝ} (l : Tendsto (value t F) atTop (𝓝 b)) :
    AntitoneOn (fun r => r^6 * (value t F r - b)) (Ioi 0) := by
  refine Profile.decay _ (certified h a m) ?_ l
  intro r p
  simp only [profile,neg_neg]
  exact spine_deriv h.regular p


end
end Theory.WilsonLaplace
