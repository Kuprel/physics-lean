import math.WilsonFatBox
import math.WilsonHalves
import math.WilsonCurrentSum

/-!
# Paths of fat lines in two slices

`trail a m j y X b` is the path of lines of level j from X to X + B^j b in a slice orthogonal to the
axis a, and `slack a m j y X b s` is the loop which compares this path with the one at the distance
s. The first part of this module collects the behaviour of both under translations and reflections,
their continuity, the links on which they depend, and the composition of two distances.

The second part is about any unitary function f of the links of one slice, for example a fat line or
a path of fat lines. Compare f in the slice of X with f in the slice at the distance s, carried back
by the poles at both ends (`gap`). The norm of this difference in L^q is at most C q √|s| times the
norm for s = 1 in L^(4q) (`climb`). It is a sum of odd currents along the axis, so the bound follows
from `Limit.odd_sum`.
-/

set_option autoImplicit false

namespace Theory.WilsonSlack
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The path of lines of level j from X to X + B^j b in a slice. -/
def trail (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X b : Axis → ℤ) : Uni N :=
  way (knits (others a) m j (shift X y)) 0 b

/-- The loop which compares the path from X to X + B^j b in two slices at the distance s. -/
def slack (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X b : Axis → ℤ) (s : ℤ) : Uni N :=
  (poles a m (j+1) y X s)⁻¹ * trail a m j y X b * poles a m j y (X + wide m ^ j • b) s *
    (trail a m j y (X + s • unit a) b)⁻¹

end
end Theory.WilsonSlack

namespace Theory.WilsonSlackA
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open Theory.WilsonSlack
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

section
variable {a : Axis} {m j : ℕ} {y y' : Cell → Uni N} {X b : Axis → ℤ}

/-- The displacements of a brick have no component along the axis. -/
theorem brick_flat (hb : b ∈ brick (others a) m) : b a = 0 := by
  have h := mem_brick.mp hb a
  rwa [ite_eq_right (by simp [others])] at h

theorem negate_flat (h : b a = 0) : negate a b = b := by
  funext i
  rw [negate_apply]
  split_ifs with k
  · rw [k,h,neg_zero]
  · rfl

/-! ## Paths -/

theorem trail_shift (Z : Axis → ℤ) :
    trail a m j (shift Z y) X b = trail a m j y (X + Z) b := by
  rw [trail,shift_shift,trail]

/-- The reflection of the axis a does not change the path in the slice x_a = 0. -/
theorem trail_reflect (h : b a = 0) :
    trail a m j (reflectAlong a y) X b = trail a m j y (negate a X) b := by
  rw [trail,WilsonFat.shift_reflect,knits_reflect,way_reflect,negate_zero,negate_flat h,trail]

theorem trail_cont (a : Axis) (m j : ℕ) (X b : Axis → ℤ) :
    Continuous fun y : Cell → Uni N => trail a m j y X b :=
  (way_cont 0 b).comp ((knits_cont (others a) m j).comp (WilsonFat.shift_cont X))

/-- A path depends only on links of its slice near X. -/
theorem trail_same (hb : b ∈ brick (others a) m)
    (h : Same (X - rad (others a) (span m (j+1))) (X + rad (others a) (span m (j+1))) y y') :
    trail a m j y X b = trail a m j y' X b := by
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad (others a) (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
  have h' := Same.shift h X
  refine way_same (lo := -rad (others a) m) (hi := rad (others a) m) (fun e he => ?_)
    (neg_nonpos.mpr r0) r0 (by rwa [zero_add]) (by rwa [zero_add])
  refine knits_same (h'.mono ?_ ?_)
  · have k := low_le (A := others a) (m := m) j (y := 0) (z := e.1)
      (by rw [smul_zero,zero_sub]; exact he.1)
    have e : low (others a) m (j+1) 0 = X - rad (others a) (span m (j+1)) - X := by
      rw [low,smul_zero]
      abel
    exact e.symm.trans_le k
  · have k := le_high (A := others a) (m := m) j (y := 0) (z := e.1 + unit e.2)
      (by rw [smul_zero,zero_add]; exact he.2)
    refine k.trans_eq ?_
    rw [high,smul_zero]
    abel

/-- The pole of the next level is the average over the paths of a block. -/
theorem pole_trail (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) :
    pole a m (j+1) y X = mid (brick (others a) m) 0 (fun b => trail a m j y X b *
      pole a m j y (X + wide m ^ j • b) * (trail a m j y (X + unit a) b)⁻¹) := by
  rw [pole_succ]
  congr 1
  funext b
  rw [rung,smul_zero,zero_add]
  rfl

/-! ## Loops -/

theorem slack_shift (Z : Axis → ℤ) (s : ℤ) :
    slack a m j (shift Z y) X b s = slack a m j y (X + Z) b s := by
  rw [slack,poles_shift,poles_shift,trail_shift,trail_shift,slack,add_right_comm X (_ • b),
    add_right_comm X (_ • unit a)]

/-- The reflection at the slice of X exchanges the two sides. -/
theorem slack_reflect (h : b a = 0) (s : ℤ) :
    slack a m j (reflectAlong a y) X b s = slack a m j y (negate a X) b (-s) := by
  rw [slack,poles_reflect_same,poles_reflect_same,trail_reflect h,trail_reflect h,slack,negate_add,
    negate_add,negate_smul,negate_smul,negate_flat h,negate_unit_self,smul_neg,neg_smul]

theorem slack_cont (a : Axis) (m j : ℕ) (X b : Axis → ℤ) (s : ℤ) :
    Continuous fun y : Cell → Uni N => slack a m j y X b s :=
  (((poles_cont a m (j+1) X s).inv.mul (trail_cont a m j X b)).mul
    (poles_cont a m j (X + wide m ^ j • b) s)).mul (trail_cont a m j (X + s • unit a) b).inv

theorem slack_zero : slack a m j y X b 0 = 1 := by
  rw [slack,poles_zero,poles_zero,zero_smul,add_zero,inv_one,one_mul,mul_one,mul_inv_cancel]

/-- **Two distances after each other.** -/
theorem slack_add (s t : ℤ) : slack a m j y X b (s+t) =
    (poles a m (j+1) y (X + s • unit a) t)⁻¹ * slack a m j y X b s *
      poles a m (j+1) y (X + s • unit a) t * slack a m j y (X + s • unit a) b t := by
  rw [slack,slack,slack,poles_add,poles_add,add_right_comm X (_ • b),add_smul,add_assoc X]
  group

/-- The loop in the opposite direction. -/
theorem slack_neg (s : ℤ) : slack a m j y (X + s • unit a) b (-s) =
    poles a m (j+1) y X s * (slack a m j y X b s)⁻¹ * (poles a m (j+1) y X s)⁻¹ := by
  rw [slack,slack,poles_neg,poles_neg,add_sub_cancel_right,neg_smul,add_neg_cancel_right,
    add_right_comm X (_ • unit a),add_sub_cancel_right]
  group

/-- For one step the loops have the average 1. -/
theorem mid_slack (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) :
    mid (brick (others a) m) 0 (fun b => slack a m j y X b 1) = 1 := by
  have e : (fun b => slack a m j y X b 1) = fun b => (pole a m (j+1) y X)⁻¹ *
      (trail a m j y X b * pole a m j y (X + wide m ^ j • b) *
        (trail a m j y (X + unit a) b)⁻¹) := by
    funext b
    rw [slack,poles_one,poles_one,one_smul]
    group
  rw [e,mid_left,← pole_trail,inv_mul_cancel]

/-- The loop over n steps depends only on links near the segment from X to X + n e_a. -/
theorem slack_same (hb : b ∈ brick (others a) m) (n : ℕ)
    (h : Same (X - rad (others a) (span m (j+1)))
      (X + (n:ℤ) • unit a + rad (others a) (span m (j+1))) y y') :
    slack a m j y X b n = slack a m j y' X b n := by
  let r := rad (others a) (span m (j+1))
  obtain ⟨b1,b2⟩ := brick_rad hb
  have u0 : (0 : Axis → ℤ) ≤ (n:ℤ) • unit a := zsmul_nonneg (unit_nonneg a) (Nat.cast_nonneg n)
  have p := (pow_pos (wide_pos m) j).le
  have e : r = rad (others a) (span m j) + wide m ^ j • rad (others a) (m:ℤ) := by
    rw [← rad_smul,← rad_add]
    rfl
  have c1 : -(wide m ^ j • rad (others a) (m:ℤ)) ≤ wide m ^ j • b := by
    rw [← smul_neg]
    exact zsmul_le_zsmul_right p b1
  have c2 : wide m ^ j • b ≤ wide m ^ j • rad (others a) (m:ℤ) := zsmul_le_zsmul_right p b2
  have p1 := poles_ahead (m := m) (j := j+1) n h
  have p2 : poles a m j y (X + wide m ^ j • b) n = poles a m j y' (X + wide m ^ j • b) n := by
    refine poles_ahead n (h.mono ?_ ?_)
    · change X - r ≤ _
      rw [e]
      calc _ = X + -(wide m ^ j • rad (others a) (m:ℤ)) - rad (others a) (span m j) := by abel
        _ ≤ _ := sub_le_sub_right (add_le_add_right c1 X) _
    · change _ ≤ X + (n:ℤ) • unit a + r
      rw [e]
      calc _ ≤ X + wide m ^ j • rad (others a) (m:ℤ) + (n:ℤ) • unit a +
            rad (others a) (span m j) := by gcongr
        _ = _ := by abel
  have t1 : trail a m j y X b = trail a m j y' X b := by
    refine trail_same hb (h.mono le_rfl ?_)
    gcongr
    exact le_add_of_nonneg_right u0
  have t2 : trail a m j y (X + (n:ℤ) • unit a) b = trail a m j y' (X + (n:ℤ) • unit a) b := by
    refine trail_same hb (h.mono ?_ le_rfl)
    gcongr
    exact le_add_of_nonneg_right u0
  rw [slack,slack,p1,p2,t1,t2]

end

/-! ## The change over many steps -/

section
open Theory.WilsonCarrier Theory.WilsonCurrentSum

/-- A unitary function of the links of the slice of X, for each site X. -/
structure Flat (a : Axis) (f : (Cell → Uni N) → (Axis → ℤ) → Uni N) : Prop where
  cont : Continuous fun y => f y 0
  move : ∀ Z y X, f (shift Z y) X = f y (X + Z)
  turn : ∀ y, f (reflectAlong a y) 0 = f y 0
  near : ∃ lo hi : Axis → ℤ, lo a = 0 ∧ hi a = 0 ∧ ∀ y y', Same lo hi y y' → f y 0 = f y' 0

/-- The change of f over s steps along the axis a, carried by poles of the levels i and j. -/
def gap (a : Axis) (m i j : ℕ) (Z : Axis → ℤ) (f : (Cell → Uni N) → (Axis → ℤ) → Uni N)
    (y : Cell → Uni N) (X : Axis → ℤ) (s : ℤ) : Matrix N N ℂ :=
  (f y X : Matrix N N ℂ) -
    (poles a m i y X s * f y (X + s • unit a) * (poles a m j y (X + Z) s)⁻¹ : Uni N)

omit [Extra] in
/-- The distance of two unitary matrices, seen from the other ends. -/
theorem norm_turn (p q u v : Uni N) : ‖(v : Matrix N N ℂ) - (p⁻¹ * u * (q⁻¹)⁻¹ : Uni N)‖ =
    ‖(u : Matrix N N ℂ) - (p * v * q⁻¹ : Uni N)‖ := by
  have e : (p : Matrix N N ℂ) * ((v : Matrix N N ℂ) - (p⁻¹ * u * (q⁻¹)⁻¹ : Uni N)) *
      (q⁻¹ : Uni N) = -((u : Matrix N N ℂ) - (p * v * q⁻¹ : Uni N)) := by
    have e1 : (p : Matrix N N ℂ) * (p⁻¹ * u * (q⁻¹)⁻¹ : Uni N) * (q⁻¹ : Uni N) = u := by
      rw [← Submonoid.coe_mul,← Submonoid.coe_mul]
      congr 1
      group
    rw [mul_sub,sub_mul,e1,neg_sub,Submonoid.coe_mul,Submonoid.coe_mul]
  rw [← norm_uni_mul p,← norm_mul_uni q⁻¹,e,norm_neg]

theorem rad_axis (a : Axis) (r : ℤ) : rad (others a) r a = 0 := by simp [rad,others]

theorem unit_axis (a c : Axis) : (unit c : Axis → ℤ) a = if c = a then 1 else 0 := by
  by_cases h : c = a
  · subst h; simp [unit]
  · simp [unit,h,Ne.symm h]

section
variable {a : Axis} {m i j : ℕ} {X Z : Axis → ℤ} {f : (Cell → Uni N) → (Axis → ℤ) → Uni N}

theorem gap_shift (hf : Flat a f) (W : Axis → ℤ) (y : Cell → Uni N) (s : ℤ) :
    gap a m i j Z f (shift W y) X s = gap a m i j Z f y (X + W) s := by
  rw [gap,hf.move,hf.move,poles_shift,poles_shift,gap,add_right_comm X (_ • unit a),
    add_right_comm X Z]

theorem flat_cont (hf : Flat a f) (X : Axis → ℤ) : Continuous fun y => f y X := by
  refine (hf.cont.comp (WilsonFat.shift_cont X)).congr fun y => ?_
  change f (shift X y) 0 = _
  rw [hf.move,zero_add]

theorem gap_cont (hf : Flat a f) (X : Axis → ℤ) (s : ℤ) :
    Continuous fun y => gap a m i j Z f y X s :=
  (continuous_subtypeVal.comp (flat_cont hf X)).sub (continuous_subtypeVal.comp
    (((poles_cont a m i X s).mul (flat_cont hf (X + s • unit a))).mul
      (poles_cont a m j (X + Z) s).inv))

/-- The change in the opposite direction has the same size. -/
theorem norm_gap_neg (y : Cell → Uni N) (s : ℤ) :
    ‖gap a m i j Z f y (X + s • unit a) (-s)‖ = ‖gap a m i j Z f y X s‖ := by
  rw [gap,gap,poles_neg,poles_neg,add_sub_cancel_right,neg_smul,add_neg_cancel_right,
    add_right_comm X (_ • unit a),add_sub_cancel_right,norm_turn]

end

/-! ## The change over one step is an odd current -/

section
variable {G : Type} [Group G] [TopologicalSpace G] {R : Colour G N} {a : Axis} {m i j : ℕ}
  {X Z : Axis → ℤ} {f : (Cell → Uni N) → (Axis → ℤ) → Uni N}

/-- The pole at the site X as a function of the configuration. -/
def post (R : Colour G N) (a : Axis) (m j : ℕ) (X : Axis → ℤ) (x : Cell → G) : Uni N :=
  pole a m j (field R x) X

theorem post_cont : Continuous (post R a m j X) := (pole_cont a m j X).comp (field_cont R)

/-- A pole depends only on the links between its two slices. -/
theorem post_slab [IsTopologicalGroup G] (hX : X a = 0) :
    Needs (InSlab a 1) (post R a m j X) := by
  refine needs_box R (fun e he => ?_) fun y y' => pole_same (m := m) (j := j) (a := a) (X := X)
  have h1 := he.1 a
  have h2 := he.2 a
  simp only [Pi.add_apply,Pi.sub_apply,rad_axis,unit_axis,hX,ite_true] at h1 h2
  refine ⟨by omega,?_,fun k => ?_⟩
  · split_ifs at h2 <;> push_cast <;> omega
  · rw [ite_eq_left k] at h2
    push_cast
    omega

/-- The reflection of the slab maps a pole to its inverse. -/
theorem post_turn (hX : X a = 0) (x : Cell → G) :
    post R a m j X (turnSlab a 1 x) = (post R a m j X x)⁻¹ := by
  rw [post,field_turnSlab,turnSlab,one_smul,pole_reflect_same,pole_shift,negate_flat hX,
    sub_add_cancel,post]

/-- The products of the poles. -/
theorem rise_post (t : ℕ) (x : Cell → G) :
    rise a (post R a m j X) t x = poles a m j (field R x) X t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rise,ih,Nat.cast_succ,poles_succ,post,field_shift,pole_shift,natCast_zsmul]

theorem flat_slab [IsTopologicalGroup G] (hf : Flat a f) :
    Needs (fun e => e.1 a = 0 ∧ e.2 ≠ a) fun x : Cell → G => f (field R x) 0 := by
  obtain ⟨lo,hi,l,u,use⟩ := hf.near
  refine needs_box R (fun e he => ?_) use
  have h1 := he.1 a
  have h2 := he.2 a
  simp only [Pi.add_apply,unit_axis,l,u] at h1 h2
  split_ifs at h2 with k
  · omega
  · exact ⟨by omega,k⟩

/-- The change over one step. -/
def drift (R : Colour G N) (a : Axis) (m i j : ℕ) (Z : Axis → ℤ)
    (f : (Cell → Uni N) → (Axis → ℤ) → Uni N) (x : Cell → G) : Matrix N N ℂ :=
  gap a m i j Z f (field R x) 0 1

theorem drift_eq (x : Cell → G) : drift R a m i j Z f x = (f (field R x) 0 : Matrix N N ℂ) -
    (post R a m i 0 x * f (field R x) (unit a) * (post R a m j Z x)⁻¹ : Uni N) := by
  rw [drift,gap,poles_one,poles_one,one_smul,zero_add,zero_add]
  rfl

/-- The reflection of the slab exchanges the two slices, so it changes the sign of the current. -/
theorem drift_odd [IsTopologicalGroup G] (hf : Flat a f) (hZ : Z a = 0) :
    Odd a (post R a m i 0) (post R a m j Z) (drift R a m i j Z f) where
  contu := post_cont
  contv := post_cont
  contm := (gap_cont hf 0 1).comp (field_cont R)
  slabu := post_slab rfl
  slabv := post_slab hZ
  slabm := by
    have s1 := flat_slab (R := R) hf
    have s2 := needs_shift (q := InSlab a 1) s1 (unit a) fun e he => by
      refine ⟨?_,?_,fun k => absurd k he.2⟩ <;> simp [he.1,unit]
    have s3 := needs_mono (q := InSlab a 1) s1 fun e he => ⟨he.1.ge,by simp [he.1],
      fun k => absurd k he.2⟩
    have s4 := post_slab (R := R) (m := m) (j := i) (X := 0) (a := a) rfl
    have s5 := post_slab (R := R) (m := m) (j := j) hZ
    have s6 := needs_two s3 (needs_two (needs_two s4 s2 fun p q => p * q) s5 fun p q => p * q⁻¹)
      fun p q => (p : Matrix N N ℂ) - (q : Matrix N N ℂ)
    obtain ⟨s,up,use⟩ := s6
    refine ⟨s,up,fun x x' k => ?_⟩
    have u := use x x' k
    simp only [field_shift,hf.move,zero_add] at u
    rw [drift_eq,drift_eq]
    exact u
  turnu := post_turn rfl
  turnv := post_turn hZ
  turnm x := by
    have t1 : f (field R (turnSlab a 1 x)) 0 = f (field R x) (unit a) := by
      rw [field_turnSlab,turnSlab,one_smul,hf.turn,hf.move,zero_add]
    have t2 : f (field R (turnSlab a 1 x)) (unit a) = f (field R x) 0 := by
      have k := hf.move (unit a) (field R (turnSlab a 1 x)) 0
      rw [zero_add] at k
      rw [← k,← field_shift,shift_turnSlab a 0,turnSlab_zero,field_reflect,hf.turn]
    rw [drift_eq,drift_eq,t1,t2,post_turn rfl,post_turn hZ,inv_inv]
    generalize post R a m i 0 x = p
    generalize post R a m j Z x = q
    generalize f (field R x) 0 = u
    generalize f (field R x) (unit a) = v
    have e : (v : Matrix N N ℂ) = (p⁻¹ : Uni N) * (p * v * q⁻¹ : Uni N) * (q : Matrix N N ℂ) := by
      rw [← Submonoid.coe_mul,← Submonoid.coe_mul]
      congr 1
      group
    rw [← WilsonCayley.coe_inv p,mul_sub,sub_mul,← e,neg_sub,Submonoid.coe_mul,Submonoid.coe_mul]

/-! ## Many steps -/

/-- The sum of the transported changes is the change over all steps. -/
theorem total_drift (hf : Flat a f) (T : ℕ) (x : Cell → G) :
    WilsonCurrentSum.total a (post R a m i 0) (post R a m j Z) (drift R a m i j Z f) T x =
      gap a m i j Z f (field R x) 0 T := by
  induction T with
  | zero =>
    rw [WilsonCurrentSum.total,sum_range_zero,gap,Nat.cast_zero,poles_zero,poles_zero,zero_smul,
      add_zero,one_mul,inv_one,mul_one,sub_self]
  | succ T ih =>
    have e : drift R a m i j Z f (shift (T • unit a) x) =
        gap a m i j Z f (field R x) ((T:ℤ) • unit a) 1 := by
      rw [drift,field_shift,gap_shift hf,zero_add,natCast_zsmul]
    rw [WilsonCurrentSum.total,sum_range_succ]
    change WilsonCurrentSum.total a (post R a m i 0) (post R a m j Z) _ T x + _ = _
    rw [ih,e,rise_post,rise_post,gap,gap,gap,Nat.cast_succ,poles_succ,poles_succ,poles_one,
      poles_one,one_smul,add_smul,one_smul,zero_add,zero_add,zero_add,
      add_comm ((T:ℤ) • unit a) Z]
    generalize poles a m i (field R x) 0 T = p
    generalize poles a m j (field R x) Z T = q
    generalize pole a m i (field R x) ((T:ℤ) • unit a) = p'
    generalize pole a m j (field R x) (Z + (T:ℤ) • unit a) = q'
    generalize f (field R x) ((T:ℤ) • unit a) = v
    generalize f (field R x) ((T:ℤ) • unit a + unit a) = w
    have e1 : (p : Matrix N N ℂ) * (v : Matrix N N ℂ) * (q : Matrix N N ℂ)ᴴ =
        (p * v * q⁻¹ : Uni N) := rfl
    have e2 : (p : Matrix N N ℂ) * (p' * w * q'⁻¹ : Uni N) * (q : Matrix N N ℂ)ᴴ =
        (p * p' * w * (q * q')⁻¹ : Uni N) := by
      rw [← WilsonCayley.coe_inv q,← Submonoid.coe_mul,← Submonoid.coe_mul]
      congr 1
      group
    rw [mul_sub,sub_mul,e1,e2]
    abel

end

end

/-- **The change over many steps.** The constant depends only on the size of the matrices. -/
theorem climb (N : Type) [Fintype N] [DecidableEq N] : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)},
    Limit R ν β P → ∀ {a : Axis} {m i j : ℕ} {Z : Axis → ℤ}
      {f : (Cell → Uni N) → (Axis → ℤ) → Uni N}, Flat a f → Z a = 0 → ∀ {q : ℕ}, 2 ≤ q →
    ∀ {δ : ℝ}, Small P (4*q) (fun x => gap a m i j Z f (field R x) 0 1) δ →
    ∀ (s : ℤ) (X : Axis → ℤ),
      Small P q (fun x => gap a m i j Z f (field R x) X s) (C * q * √|(s:ℝ)| * δ) := by
  obtain ⟨C,C0,key⟩ := WilsonVacuum.Limit.odd_sum N
  refine ⟨C,C0,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h a m i j Z f hf hZ q hq δ small
  have := h.prob
  have ahead (T : ℕ) (X : Axis → ℤ) :
      Small P q (fun x => gap a m i j Z f (field R x) X T) (C * q * √T * δ) := by
    have k := (key h (drift_odd (R := R) (m := m) (i := i) (j := j) hf hZ) hq small T).comp
      (h.translate X)
    refine k.of_eq fun x => ?_
    rw [total_drift hf,field_shift,gap_shift hf,zero_add]
  intro s X
  rcases Int.eq_nat_or_neg s with ⟨T,rfl | rfl⟩
  · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg T)]
    exact ahead T X
  · rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg T)]
    have k := ahead T (X - (T:ℤ) • unit a)
    refine k.of_norm_le (WilsonField.cont_int P ((gap_cont hf X (-(T:ℤ))).comp
      (field_cont R))).aestronglyMeasurable fun x => ?_
    have e := norm_gap_neg (a := a) (m := m) (i := i) (j := j) (X := X - (T:ℤ) • unit a) (Z := Z)
      (f := f) (field R x) T
    rw [sub_add_cancel] at e
    exact e.le

end
end Theory.WilsonSlackA
