import math.WilsonCarrier
import math.WilsonFatBox
import math.WilsonHalves

/-!
# A sum of differences along an axis gains by reflection

Let g and w be two families of lines of length ℓ along the axis c, and let D = g - w. The sum of
2m+1 consecutive differences D, carried to one site by the products of the lines w, is at most 2m+1
times one difference. By reflection at the middle site the bound is smaller by the factor 1 - 1/(8k)
for the norm in L^(2k), up to terms of the second order (`Limit.fold_chain`). For this the
differences on the right of the middle site are carried by a path t which stays on the right side.

The reflection at the middle site maps the differences on the left to the adjoints of the
differences on the right (`haul_reflect`). A carried difference is a unitary matrix minus 1, so its
adjoint is its negative up to a square (`haul_skew`). Hence the whole sum is E - θE up to errors and
three terms (`fold_split`), where E is the sum on the right, and `Limit.fold_sub` gives the gain.
-/

set_option autoImplicit false

namespace Theory.WilsonFoldChain
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- A family of lines of length ℓ in the direction c, each of which depends only on links at a
distance of at most r from it. -/
structure Beam (c : Axis) (ℓ r : ℤ) (g : (Cell → Uni N) → (Axis → ℤ) → Uni N) : Prop where
  cont : ∀ X, Continuous fun y => g y X
  gauge : ∀ h y X, g (regauge h y) X = h X * g y X * (h (X + ℓ • unit c))⁻¹
  move : ∀ Z y X, g (shift Z y) X = g y (X + Z)
  turn : ∀ y X, g (reflectAlong c y) X = (g y (negate c X - ℓ • unit c))⁻¹
  near : ∀ X, ∃ lo hi : Axis → ℤ, X c - r ≤ lo c ∧ hi c ≤ X c + ℓ + r ∧
    ∀ y y', Same lo hi y y' → g y X = g y' X

/-- A family of paths from X to X + ℓ e_c which depend only on links on one side of X. -/
structure Cone (c : Axis) (ℓ : ℤ) (t : (Cell → Uni N) → (Axis → ℤ) → Uni N) : Prop where
  cont : ∀ X, Continuous fun y => t y X
  gauge : ∀ h y X, t (regauge h y) X = h X * t y X * (h (X + ℓ • unit c))⁻¹
  move : ∀ Z y X, t (shift Z y) X = t y (X + Z)
  half : ∀ X, ∃ lo hi : Axis → ℤ, X c ≤ lo c ∧ ∀ y y', Same lo hi y y' → t y X = t y' X

/-- The product of k consecutive lines from X. -/
def relay (w : (Cell → Uni N) → (Axis → ℤ) → Uni N) (c : Axis) (ℓ : ℤ) (y : Cell → Uni N)
    (X : Axis → ℤ) (k : ℕ) : Uni N := leg (fun e => w y (X + ℓ • e.1)) 0 c k

/-! ## Matrices -/

omit [Extra] in
/-- The matrix D between two paths changes little if the common first piece of the paths is changed
from a to b. -/
theorem swap_bound (a b u v : Uni N) (D : Matrix N N ℂ) :
    ‖((b * u : Uni N) : Matrix N N ℂ) * D * ((b * v : Uni N) : Matrix N N ℂ)ᴴ -
      ((a * u : Uni N) : Matrix N N ℂ) * D * ((a * v : Uni N) : Matrix N N ℂ)ᴴ‖ ≤
      2 * (‖(a : Matrix N N ℂ) - b‖ * ‖D‖) := by
  let K : Matrix N N ℂ := u * D * (v : Matrix N N ℂ)ᴴ
  let d : Matrix N N ℂ := (b : Matrix N N ℂ) - a
  have k : ‖K‖ = ‖D‖ := by rw [norm_mul_star,norm_uni_mul]
  have e : ((b * u : Uni N) : Matrix N N ℂ) * D * ((b * v : Uni N) : Matrix N N ℂ)ᴴ -
      ((a * u : Uni N) : Matrix N N ℂ) * D * ((a * v : Uni N) : Matrix N N ℂ)ᴴ =
      d * K * (b : Matrix N N ℂ)ᴴ + a * (K * dᴴ) := by
    simp only [K,d,Submonoid.coe_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub]
    noncomm_ring
  have n1 : ‖d * K * (b : Matrix N N ℂ)ᴴ‖ ≤ ‖d‖ * ‖D‖ := by
    rw [norm_mul_star,← k]
    exact norm_mul_le _ _
  have n2 : ‖(a : Matrix N N ℂ) * (K * dᴴ)‖ ≤ ‖D‖ * ‖d‖ := by
    rw [norm_uni_mul,← k]
    exact (norm_mul_le _ _).trans_eq (by rw [Matrix.frobenius_norm_conjTranspose])
  rw [e,norm_sub_rev (a : Matrix N N ℂ)]
  refine (norm_add_le _ _).trans ?_
  linarith only [n1,n2]

omit [Extra] in
/-- A unitary matrix minus 1 is skew up to a square. -/
theorem skew_bound (u : Uni N) : ‖((u : Matrix N N ℂ) - 1) + ((u : Matrix N N ℂ) - 1)ᴴ‖ ≤
    ‖(u : Matrix N N ℂ) - 1‖^2 := by
  have e : ((u : Matrix N N ℂ) - 1) + ((u : Matrix N N ℂ) - 1)ᴴ =
      -(((u : Matrix N N ℂ) - 1) * ((u : Matrix N N ℂ) - 1)ᴴ) := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,mul_sub,coe_mul_star]
    noncomm_ring
  rw [e,norm_neg,pow_two]
  exact (norm_mul_le _ _).trans_eq (by rw [Matrix.frobenius_norm_conjTranspose])

omit [Extra] in
/-- A sum over 2n+3 consecutive integers around 0. -/
theorem split_sum {E : Type*} [AddCommMonoid E] (f : ℤ → E) (n : ℕ) :
    ∑ i ∈ range (2*(n+1)+1), f ((i:ℤ) - ((n+1 : ℕ) : ℤ)) =
      ∑ i ∈ range n, f (-((i:ℤ)+1) - 1) + ∑ i ∈ range n, f ((i:ℤ)+1) +
        (f (-1) + f 0 + f ((n:ℤ)+1)) := by
  have a : ∑ i ∈ range n, f ((i:ℤ) - ((n+1 : ℕ) : ℤ)) = ∑ i ∈ range n, f (-((i:ℤ)+1) - 1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => congrArg f ?_
    have := mem_range.mp hi
    omega
  have b : ∑ i ∈ range n, f (((n+(i+1+1) : ℕ) : ℤ) - ((n+1 : ℕ) : ℤ)) =
      ∑ i ∈ range n, f ((i:ℤ)+1) := sum_congr rfl fun i _ => congrArg f (by push_cast; ring)
  rw [show 2*(n+1)+1 = n+(n+1+1+1) by ring,sum_range_add,a,sum_range_succ,sum_range_succ',
    sum_range_succ',b,show ((n+(0+1) : ℕ) : ℤ) - ((n+1 : ℕ) : ℤ) = 0 by push_cast; ring,
    show ((n+0 : ℕ) : ℤ) - ((n+1 : ℕ) : ℤ) = -1 by push_cast; ring,
    show ((n+(n+1+1) : ℕ) : ℤ) - ((n+1 : ℕ) : ℤ) = (n:ℤ)+1 by push_cast; ring]
  abel

/-! ## The path along the lines -/

section
variable (g w : (Cell → Uni N) → (Axis → ℤ) → Uni N) (c : Axis) (ℓ : ℤ) (y : Cell → Uni N)

/-- The lines of a family between the sites ℓ v. -/
def beads : Cell → Uni N := fun e => w y (ℓ • e.1)

/-- The path from the site 0 to the site j ℓ e_c along the lines w. -/
def rail (j : ℤ) : Uni N := leg (beads w ℓ y) 0 c j

/-- The difference of the two lines from the site j ℓ e_c. -/
def lag (j : ℤ) : Matrix N N ℂ :=
  (g y ((j*ℓ) • unit c) : Matrix N N ℂ) - (w y ((j*ℓ) • unit c) : Matrix N N ℂ)

/-- The difference at the site j ℓ e_c, carried to the site 0. -/
def haul (j : ℤ) : Matrix N N ℂ :=
  (rail w c ℓ y j : Matrix N N ℂ) * lag g w c ℓ y j * (rail w c ℓ y (j+1) : Matrix N N ℂ)ᴴ

theorem rail_succ (j : ℤ) :
    rail w c ℓ y (j+1) = rail w c ℓ y j * w y ((j*ℓ) • unit c) := by
  rw [rail,leg_succ,rail,beads,zero_add,smul_smul,mul_comm ℓ]

theorem norm_haul (j : ℤ) : ‖haul g w c ℓ y j‖ = ‖lag g w c ℓ y j‖ := by
  rw [haul,norm_mul_star,norm_uni_mul]

/-- The carried difference is skew up to a square. -/
theorem haul_skew (j : ℤ) :
    ‖haul g w c ℓ y j + (haul g w c ℓ y j)ᴴ‖ ≤ ‖lag g w c ℓ y j‖^2 := by
  have e : haul g w c ℓ y j = ((rail w c ℓ y j * g y ((j*ℓ) • unit c) *
      (rail w c ℓ y (j+1))⁻¹ : Uni N) : Matrix N N ℂ) - 1 := by
    rw [haul,lag,mul_sub,sub_mul,← Submonoid.coe_mul _ _ (w y _),← rail_succ,coe_mul_star]
    simp only [Submonoid.coe_mul,WilsonCayley.coe_inv]
  rw [← norm_haul,e]
  exact skew_bound _

/-- The path from the site -mℓ e_c. -/
theorem relay_rail (m : ℤ) (i : ℕ) : relay w c ℓ y ((-m*ℓ) • unit c) i =
    (rail w c ℓ y (-m))⁻¹ * rail w c ℓ y (i-m) := by
  have a := leg_add (beads w ℓ y) 0 c (-m) i
  have b : relay w c ℓ y ((-m*ℓ) • unit c) i = leg (beads w ℓ y) (0 + -m • unit c) c i := by
    rw [relay,← leg_shift]
    refine congrArg (fun x => leg x 0 c i) (funext fun e => ?_)
    change w y _ = w y (ℓ • (e.1 + -m • unit c))
    congr 1
    module
  rw [b,eq_inv_mul_iff_mul_eq,rail,rail,← a]
  congr 1
  ring

theorem relay_shift (Z X : Axis → ℤ) (hw : ∀ Z y X, w (shift Z y) X = w y (X + Z)) (i : ℕ) :
    relay w c ℓ (shift Z y) X i = relay w c ℓ y (X + Z) i := by
  refine congrArg (fun x => leg x 0 c i) (funext fun e => ?_)
  rw [hw,add_right_comm]

/-- The sum of n differences from the site X, carried to X along the lines w. -/
def tow (X : Axis → ℤ) (n : ℕ) : Matrix N N ℂ := ∑ i ∈ range n,
  (relay w c ℓ y X i : Matrix N N ℂ) * ((g y (X + ((i:ℤ)*ℓ) • unit c) : Matrix N N ℂ) -
    (w y (X + ((i:ℤ)*ℓ) • unit c) : Matrix N N ℂ)) * (relay w c ℓ y X (i+1) : Matrix N N ℂ)ᴴ

theorem tow_shift (Z X : Axis → ℤ) (hg : ∀ Z y X, g (shift Z y) X = g y (X + Z))
    (hw : ∀ Z y X, w (shift Z y) X = w y (X + Z)) (n : ℕ) :
    tow g w c ℓ (shift Z y) X n = tow g w c ℓ y (X + Z) n := by
  refine sum_congr rfl fun i _ => ?_
  rw [relay_shift _ _ _ _ _ _ hw,relay_shift _ _ _ _ _ _ hw,hg,hw,add_right_comm]

/-- The sum from the site -mℓ e_c has the norm of the sum which is carried to the site 0. -/
theorem norm_tow (m n : ℕ) : ‖tow g w c ℓ y ((-(m:ℤ)*ℓ) • unit c) n‖ =
    ‖∑ i ∈ range n, haul g w c ℓ y ((i:ℤ) - (m:ℤ))‖ := by
  have a : tow g w c ℓ y ((-(m:ℤ)*ℓ) • unit c) n =
      (rail w c ℓ y (-m) : Matrix N N ℂ)ᴴ * (∑ i ∈ range n, haul g w c ℓ y ((i:ℤ) - (m:ℤ))) *
        (rail w c ℓ y (-m) : Matrix N N ℂ) := by
    rw [tow,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have e : (-(m:ℤ)*ℓ) • (unit c : Axis → ℤ) + ((i:ℤ)*ℓ) • unit c =
        (((i:ℤ) - m)*ℓ) • unit c := by module
    rw [relay_rail,relay_rail,e,haul,lag,Submonoid.coe_mul,Submonoid.coe_mul,WilsonCayley.coe_inv,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      show ((i+1 : ℕ) : ℤ) - (m:ℤ) = (i:ℤ) - m + 1 by push_cast; ring]
    simp only [Matrix.mul_assoc]
  rw [a,norm_mul_uni,norm_star_mul]

variable {g w c ℓ} {r : ℤ}

/-- The reflection reverses the path. -/
theorem rail_reflect (hw : Beam c ℓ r w) (j : ℤ) :
    rail w c ℓ (reflectAlong c y) j = rail w c ℓ y (-j) := by
  have a := leg_reflect_same (beads w ℓ y) c 0 j
  rw [negate_zero] at a
  rw [rail,rail,← a]
  refine leg_congr (fun s => ?_) j
  rw [reflect_same,beads,hw.turn]
  refine congrArg (fun v => (w y v)⁻¹) ?_
  change negate c (ℓ • (0 + s • unit c)) - ℓ • unit c = ℓ • negate c (0 + s • unit c + unit c)
  simp only [negate_add,negate_smul,negate_unit_self,negate_zero]
  module

theorem lag_reflect (hg : Beam c ℓ r g) (hw : Beam c ℓ r w) (j : ℤ) :
    lag g w c ℓ (reflectAlong c y) j = (lag g w c ℓ y (-j-1))ᴴ := by
  have e : negate c ((j*ℓ) • unit c) - ℓ • unit c = ((-j-1)*ℓ) • (unit c : Axis → ℤ) := by
    rw [negate_smul,negate_unit_self]
    module
  rw [lag,lag,hg.turn,hw.turn,e,Matrix.conjTranspose_sub,WilsonCayley.coe_inv,WilsonCayley.coe_inv]

theorem haul_reflect (hg : Beam c ℓ r g) (hw : Beam c ℓ r w) (j : ℤ) :
    haul g w c ℓ (reflectAlong c y) j = (haul g w c ℓ y (-j-1))ᴴ := by
  rw [haul,haul,rail_reflect y hw,rail_reflect y hw,lag_reflect y hg hw,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,sub_add_cancel,neg_add',
    Matrix.mul_assoc]

end

/-! ## The sum on one side -/

section
variable (g w : (Cell → Uni N) → (Axis → ℤ) → Uni N) (c : Axis) (ℓ : ℤ) (y : Cell → Uni N)

/-- The path which starts with a and continues with i lines w from the site ℓ e_c. -/
def arm (a : Uni N) (i : ℕ) : Uni N := a * leg (beads w ℓ y) (unit c) c i

/-- The difference at the site (i+1)ℓ e_c, carried to the site 0 along the path which starts
with a. -/
def twig (a : Uni N) (i : ℕ) : Matrix N N ℂ := (arm w c ℓ y a i : Matrix N N ℂ) *
  lag g w c ℓ y (i+1) * (arm w c ℓ y a (i+1) : Matrix N N ℂ)ᴴ

theorem norm_twig (a : Uni N) (i : ℕ) : ‖twig g w c ℓ y a i‖ = ‖lag g w c ℓ y (i+1)‖ := by
  rw [twig,norm_mul_star,norm_uni_mul]

theorem rail_arm (i : ℕ) : rail w c ℓ y ((i:ℤ)+1) = arm w c ℓ y (w y 0) i := by
  have a := leg_add (beads w ℓ y) 0 c 1 i
  rw [leg_one,zero_add,one_smul] at a
  rw [rail,add_comm,a,arm,beads,smul_zero]

theorem haul_twig (i : ℕ) : haul g w c ℓ y ((i:ℤ)+1) = twig g w c ℓ y (w y 0) i := by
  have a := rail_arm w c ℓ y (i+1)
  rw [Nat.cast_succ] at a
  rw [haul,a,rail_arm,twig]

/-- The change of the first piece of the path. -/
theorem twig_sub (a : Uni N) (i : ℕ) : ‖haul g w c ℓ y ((i:ℤ)+1) - twig g w c ℓ y a i‖ ≤
    2 * (‖(a : Matrix N N ℂ) - w y 0‖ * ‖lag g w c ℓ y ((i:ℤ)+1)‖) := by
  rw [haul_twig]
  exact swap_bound _ _ _ _ _

end

/-! ## Continuity -/

section
variable {g w : (Cell → Uni N) → (Axis → ℤ) → Uni N} (c : Axis) (ℓ : ℤ)

theorem lag_cont (hg : ∀ X, Continuous fun y => g y X) (hw : ∀ X, Continuous fun y => w y X)
    (j : ℤ) : Continuous fun y => lag g w c ℓ y j :=
  (continuous_subtype_val.comp (hg _)).sub (continuous_subtype_val.comp (hw _))

theorem beads_cont (hw : ∀ X, Continuous fun y => w y X) : Continuous fun y => beads w ℓ y :=
  continuous_pi fun _ => hw _

omit [Extra] in
theorem between_cont {A : Type*} [TopologicalSpace A] {u v : A → Uni N} {D : A → Matrix N N ℂ}
    (hu : Continuous u) (hD : Continuous D) (hv : Continuous v) :
    Continuous fun x => (u x : Matrix N N ℂ) * D x * (v x : Matrix N N ℂ)ᴴ :=
  ((continuous_subtype_val.comp hu).mul hD).mul
    (continuous_subtype_val.comp hv).matrix_conjTranspose

theorem haul_cont (hg : ∀ X, Continuous fun y => g y X) (hw : ∀ X, Continuous fun y => w y X)
    (j : ℤ) : Continuous fun y => haul g w c ℓ y j :=
  between_cont ((leg_cont 0 c j).comp (beads_cont ℓ hw)) (lag_cont c ℓ hg hw j)
    ((leg_cont 0 c (j+1)).comp (beads_cont ℓ hw))

theorem tow_cont (hg : ∀ X, Continuous fun y => g y X) (hw : ∀ X, Continuous fun y => w y X)
    (X : Axis → ℤ) (n : ℕ) : Continuous fun y => tow g w c ℓ y X n := by
  have r (i : ℕ) : Continuous fun y => relay w c ℓ y X i :=
    (leg_cont 0 c i).comp (continuous_pi fun _ => hw _)
  exact continuous_finsetSum _ fun i _ => between_cont (r i)
    ((continuous_subtype_val.comp (hg _)).sub (continuous_subtype_val.comp (hw _))) (r (i+1))

theorem twig_cont (hg : ∀ X, Continuous fun y => g y X) (hw : ∀ X, Continuous fun y => w y X)
    {a : (Cell → Uni N) → Uni N} (ha : Continuous a) (i : ℕ) :
    Continuous fun y => twig g w c ℓ y (a y) i :=
  between_cont (ha.mul ((leg_cont _ c i).comp (beads_cont ℓ hw))) (lag_cont c ℓ hg hw _)
    (ha.mul ((leg_cont _ c _).comp (beads_cont ℓ hw)))

end

/-! ## The links on one side -/

section
open Theory.WilsonCarrier
variable {g w t : (Cell → Uni N) → (Axis → ℤ) → Uni N} {c : Axis} {ℓ r : ℤ} {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : Colour G N)

omit [IsTopologicalGroup G] in
theorem beam_needs (hg : Beam c ℓ r g) {X : Axis → ℤ} (h : r ≤ X c) :
    Needs (fun e => 0 ≤ e.1 c) fun x : Cell → G => g (field R x) X := by
  obtain ⟨lo,hi,a,_,s⟩ := hg.near X
  exact needs_box R (fun e he => (sub_nonneg.mpr h).trans (a.trans (he.1 c))) s

omit [IsTopologicalGroup G] in
theorem cone_needs (ht : Cone c ℓ t) :
    Needs (fun e => 0 ≤ e.1 c) fun x : Cell → G => t (field R x) 0 := by
  obtain ⟨lo,hi,a,s⟩ := ht.half 0
  exact needs_box R (fun e he => a.trans (he.1 c)) s

theorem unit_self (c : Axis) (n : ℤ) : (n • unit c : Axis → ℤ) c = n := by simp [unit]

omit [IsTopologicalGroup G] in
theorem arm_needs (r0 : 0 ≤ r) (hr : 2*r < ℓ) (hw : Beam c ℓ r w) (ht : Cone c ℓ t) (i : ℕ) :
    Needs (fun e => 0 ≤ e.1 c) fun x : Cell → G =>
      arm w c ℓ (field R x) (t (field R x) 0) i := by
  refine needs_two (cone_needs R ht) ?_ (fun a b => a * b)
  induction i with
  | zero => exact needs_const 1
  | succ i ih =>
    have e (x : Cell → G) : leg (beads w ℓ (field R x)) (unit c) c ((i+1 : ℕ) : ℤ) =
        leg (beads w ℓ (field R x)) (unit c) c i * w (field R x) ((ℓ*(i+1)) • unit c) := by
      rw [Nat.cast_succ,leg_succ,beads]
      congr 2
      module
    simp only [e]
    refine needs_two ih (beam_needs R hw ?_) (fun a b => a * b)
    rw [unit_self]
    nlinarith only [r0,hr,Nat.cast_nonneg (α := ℤ) i]

omit [IsTopologicalGroup G] in
theorem twig_needs (r0 : 0 ≤ r) (hr : 2*r < ℓ) (hg : Beam c ℓ r g) (hw : Beam c ℓ r w)
    (ht : Cone c ℓ t) (i : ℕ) : Needs (fun e => 0 ≤ e.1 c) fun x : Cell → G =>
      twig g w c ℓ (field R x) (t (field R x) 0) i := by
  have z : r ≤ ((((i:ℤ)+1)*ℓ) • unit c : Axis → ℤ) c := by
    rw [unit_self]
    nlinarith only [r0,hr,Nat.cast_nonneg (α := ℤ) i]
  have D : Needs (fun e => 0 ≤ e.1 c) fun x : Cell → G => lag g w c ℓ (field R x) ((i:ℤ)+1) :=
    needs_two (beam_needs R hg z) (beam_needs R hw z)
      (fun a b => (a : Matrix N N ℂ) - (b : Matrix N N ℂ))
  exact needs_two (needs_two (arm_needs R r0 hr hw ht i) D (fun a b => (a : Matrix N N ℂ) * b))
    (arm_needs R r0 hr hw ht (i+1)) (fun a b => a * (b : Matrix N N ℂ)ᴴ)

omit [Fintype N] [DecidableEq N] in
theorem needs_sum {H : Type} {p : Cell → Prop} {f : ℕ → (Cell → H) → Matrix N N ℂ}
    (h : ∀ i, Needs p (f i)) (n : ℕ) : Needs p fun x => ∑ i ∈ range n, f i x := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact needs_const 0
  | succ n ih =>
    simp only [sum_range_succ]
    exact needs_two ih (h n) (fun a b => a + b)

end

/-! ## The bound -/

section
variable {g w : (Cell → Uni N) → (Axis → ℤ) → Uni N} {c : Axis} {ℓ r : ℤ}

/-- The sum of 2n+3 differences around the site 0 is the difference of a sum on one side and its
mirror image, up to errors and up to three terms. -/
theorem fold_split (hg : Beam c ℓ r g) (hw : Beam c ℓ r w) (a : (Cell → Uni N) → Uni N) (n : ℕ)
    (y : Cell → Uni N) :
    ∑ i ∈ range (2*(n+1)+1), haul g w c ℓ y ((i:ℤ) - ((n+1 : ℕ) : ℤ)) =
      (∑ i ∈ range n, twig g w c ℓ y (a y) i -
        ∑ i ∈ range n, twig g w c ℓ (reflectAlong c y) (a (reflectAlong c y)) i) +
      (∑ i ∈ range n, (haul g w c ℓ y ((i:ℤ)+1) - twig g w c ℓ y (a y) i) -
        ∑ i ∈ range n, (haul g w c ℓ (reflectAlong c y) ((i:ℤ)+1) -
          twig g w c ℓ (reflectAlong c y) (a (reflectAlong c y)) i)) +
      ∑ i ∈ range n, (haul g w c ℓ (reflectAlong c y) ((i:ℤ)+1) +
        (haul g w c ℓ (reflectAlong c y) ((i:ℤ)+1))ᴴ) +
      (haul g w c ℓ y (-1) + haul g w c ℓ y 0 + haul g w c ℓ y ((n:ℤ)+1)) := by
  have e (i : ℕ) : haul g w c ℓ y (-((i:ℤ)+1) - 1) =
      (haul g w c ℓ (reflectAlong c y) ((i:ℤ)+1))ᴴ := by
    rw [haul_reflect y hg hw,Matrix.conjTranspose_conjTranspose]
  rw [split_sum]
  simp only [e,sum_sub_distrib,sum_add_distrib]
  abel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {R : Colour G N}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- By translation the difference has the same bound at all sites. -/
theorem lag_small (h : Limit R ν β P) (hg : Beam c ℓ r g) (hw : Beam c ℓ r w) {q : ℕ} {δ : ℝ}
    (s : Small P q (fun x => (g (field R x) 0 : Matrix N N ℂ) -
      (w (field R x) 0 : Matrix N N ℂ)) δ) (j : ℤ) :
    Small P q (fun x => lag g w c ℓ (field R x) j) δ :=
  (s.comp (h.translate ((j*ℓ) • unit c))).of_eq fun x => by
    rw [field_shift,hg.move,hw.move,zero_add,lag]

/-- The bound for the sum around the site 0. -/
theorem haul_small [Nonempty N] (h : Limit R ν β P) (r0 : 0 ≤ r) (hr : 2*r < ℓ)
    {t : (Cell → Uni N) → (Axis → ℤ) → Uni N} (hg : Beam c ℓ r g) (hw : Beam c ℓ r w)
    (ht : Cone c ℓ t) {n : ℕ} {k : ℕ} (hk : 1 ≤ k) {δ δ' ω : ℝ}
    (h1 : Small P (2*k) (fun x => (g (field R x) 0 : Matrix N N ℂ) -
      (w (field R x) 0 : Matrix N N ℂ)) δ)
    (h2 : Small P (2*(2*k)) (fun x => (g (field R x) 0 : Matrix N N ℂ) -
      (w (field R x) 0 : Matrix N N ℂ)) δ')
    (h3 : Small P (2*(2*k)) (fun x => (t (field R x) 0 : Matrix N N ℂ) -
      (w (field R x) 0 : Matrix N N ℂ)) ω) :
    Small P (2*k) (fun x => ∑ i ∈ range (2*(n+1)+1),
        haul g w c ℓ (field R x) ((i:ℤ) - ((n+1 : ℕ) : ℤ)))
      ((2 - 1/(2*k)) * (n*δ) + (n*(2*(ω*δ')) + n*(2*(ω*δ'))) + n*δ'^2 + (δ+δ+δ)) := by
  have := h.prob
  have cf := field_cont (G := G) R
  have k2 : 1 ≤ 2*k := by omega
  have cH (j : ℤ) : Continuous fun x : Cell → G => haul g w c ℓ (field R x) j :=
    (haul_cont c ℓ hg.cont hw.cont j).comp cf
  have cT (i : ℕ) : Continuous fun x : Cell → G =>
      twig g w c ℓ (field R x) (t (field R x) 0) i :=
    (twig_cont c ℓ hg.cont hw.cont (ht.cont 0) i).comp cf
  have sH (j : ℤ) : Small P (2*k) (fun x => haul g w c ℓ (field R x) j) δ :=
    (lag_small h hg hw h1 j).of_norm_le (cont_int P (cH j)).aestronglyMeasurable
      fun x => (norm_haul _ _ _ _ _ _).le
  have sE : Small P (2*k) (fun x => ∑ i ∈ range n,
      twig g w c ℓ (field R x) (t (field R x) 0) i) (n*δ) := by
    have a := Small.sum (A := fun _ => δ) k2 (s := range n) fun i _ =>
      (lag_small h hg hw h1 ((i:ℤ)+1)).of_norm_le (cont_int P (cT i)).aestronglyMeasurable
        fun x => (norm_twig _ _ _ _ _ _ _).le
    simpa only [sum_const,card_range,nsmul_eq_mul] using a
  have sF := h.fold_sub c (continuous_finsetSum _ fun i _ => cT i)
    (needs_sum (twig_needs R r0 hr hg hw ht) n) hk sE
  have sK : Small P (2*k) (fun x => ∑ i ∈ range n, (haul g w c ℓ (field R x) ((i:ℤ)+1) -
      twig g w c ℓ (field R x) (t (field R x) 0) i)) (n*(2*(ω*δ'))) := by
    have a := Small.sum (A := fun _ => 2*(ω*δ')) k2 (s := range n) fun i _ =>
      ((h3.norm.mul (lag_small h hg hw h2 ((i:ℤ)+1)).norm).const_mul zero_le_two).of_le
        (cont_int P ((cH _).sub (cT i))).aestronglyMeasurable fun x => twig_sub _ _ _ _ _ _ _
    simpa only [Pi.sub_apply,sum_const,card_range,nsmul_eq_mul] using a
  have sQ : Small P (2*k) (fun x => ∑ i ∈ range n, (haul g w c ℓ (field R x) ((i:ℤ)+1) +
      (haul g w c ℓ (field R x) ((i:ℤ)+1))ᴴ)) (n*δ'^2) := by
    have a := Small.sum (A := fun _ => δ'^2) k2 (s := range n) fun i _ =>
      (lag_small h hg hw h2 ((i:ℤ)+1)).sq.of_le
        (cont_int P ((cH _).add (cH _).matrix_conjTranspose)).aestronglyMeasurable
        fun x => haul_skew _ _ _ _ _ _
    simpa only [Pi.add_apply,sum_const,card_range,nsmul_eq_mul] using a
  have θ := h.along_law c
  refine (((sF.add k2 (sK.sub k2 (sK.comp θ))).add k2 (sQ.comp θ)).add k2
    (((sH (-1)).add k2 (sH 0)).add k2 (sH ((n:ℤ)+1)))).of_eq fun x => ?_
  rw [fold_split hg hw (fun y => t y 0) n (field R x)]
  simp only [field_reflect]

omit [Extra] in
/-- For n ≥ 2 the three terms without a gain are absorbed. -/
theorem fold_number {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {δ δ' ω : ℝ} (d0 : 0 ≤ δ) (d1 : 0 ≤ δ')
    (o0 : 0 ≤ ω) : (2 - 1/(2*k)) * (n*δ) + (n*(2*(ω*δ')) + n*(2*(ω*δ'))) + n*δ'^2 + (δ+δ+δ) ≤
      (2*((n+1 : ℕ) : ℝ)+1) * (1 - 1/(8*k)) * δ +
        8*(2*((n+1 : ℕ) : ℝ)+1) * (ω*δ' + δ'^2) := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a : (1:ℝ)/(2*k) = 4 * (1/(8*k)) := by
    field_simp
    norm_num
  have q0 : (0:ℝ) ≤ 1/(8*k) := by positivity
  have u := mul_nonneg o0 d1
  have v := sq_nonneg δ'
  rw [a]
  generalize (1:ℝ)/(8*k) = q at *
  have A : 0 ≤ (2*(n:ℝ)-3) * (q*δ) := mul_nonneg (by linarith only [n2]) (mul_nonneg q0 d0)
  have B : 0 ≤ (n:ℝ) * (ω*δ') := mul_nonneg (by linarith only [n2]) u
  have C : 0 ≤ (n:ℝ) * δ'^2 := mul_nonneg (by linarith only [n2]) v
  push_cast
  linarith only [A,B,C,u,v]

end

/-- **The gain by reflection.** -/
theorem _root_.Theory.WilsonVacuum.Limit.fold_chain {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Nonempty N] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} (h : Limit R ν β P)
    {c : Axis} {ℓ r : ℤ} (r0 : 0 ≤ r) (hr : 2*r < ℓ) {g w t : (Cell → Uni N) → (Axis → ℤ) → Uni N}
    (hg : Beam c ℓ r g) (hw : Beam c ℓ r w) (ht : Cone c ℓ t) {m : ℕ} (hm : 3 ≤ m) {k : ℕ}
    (hk : 1 ≤ k) {δ δ' ω : ℝ}
    (h1 : Small P (2*k) (fun x => (g (field R x) 0 : Matrix N N ℂ) -
      (w (field R x) 0 : Matrix N N ℂ)) δ)
    (h2 : Small P (4*k) (fun x => (g (field R x) 0 : Matrix N N ℂ) -
      (w (field R x) 0 : Matrix N N ℂ)) δ')
    (h3 : Small P (4*k) (fun x => (t (field R x) 0 : Matrix N N ℂ) -
      (w (field R x) 0 : Matrix N N ℂ)) ω) (X : Axis → ℤ) :
    Small P (2*k) (fun x => ∑ i ∈ range (2*m+1),
      (relay w c ℓ (field R x) X i : Matrix N N ℂ) *
        ((g (field R x) (X + ((i:ℤ)*ℓ) • unit c) : Matrix N N ℂ) -
          (w (field R x) (X + ((i:ℤ)*ℓ) • unit c) : Matrix N N ℂ)) *
        (relay w c ℓ (field R x) X (i+1) : Matrix N N ℂ)ᴴ)
      ((2*m+1) * (1 - 1/(8*k)) * δ + 8*(2*m+1) * (ω*δ' + δ'^2)) := by
  have := h.prob
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  rw [show 4*k = 2*(2*k) by ring] at h2 h3
  let Y : Axis → ℤ := (-((n+1 : ℕ) : ℤ)*ℓ) • unit c
  have a := (haul_small h r0 hr hg hw ht (n := n) hk h1 h2 h3).mono
    (fold_number (by omega) hk h1.nonneg h2.nonneg h3.nonneg)
  have b := a.of_norm_le (f := fun x => tow g w c ℓ (field R x) Y (2*(n+1)+1))
    (cont_int P ((tow_cont c ℓ hg.cont hw.cont Y _).comp (field_cont R))).aestronglyMeasurable
    fun x => (norm_tow g w c ℓ (field R x) (n+1) _).le
  refine (b.comp (h.translate (X - Y))).of_eq fun x => ?_
  rw [field_shift,tow_shift _ _ _ _ _ _ _ hg.move hw.move,add_sub_cancel]
  rfl

end
end Theory.WilsonFoldChain
