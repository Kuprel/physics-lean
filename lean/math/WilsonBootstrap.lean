import Mathlib

/-!
# A four-dimensional purity bootstrap

For positive partition functions on even rectangular tori, assume
pressure decreases as any side grows and that directional purity
improves quadratically. A single pair of cubes with total deficit
at most 1/75 then gives exponential control on all larger cubes.

Lengths in this module count pairs of lattice slices. The constant
in the pressure definition differs by a factor 16 from pressure
per lattice site. Only ratios at fixed bare parameters occur.

The directional and simultaneous doubling method comes from the
periodic spin-one Haldane gap argument and Grover's generalization
(https://arxiv.org/abs/2611.07400). For a related scalar recursion
see https://rstation.ai/problems/yang_mills/papers/4. We control each
intermediate volume directly by the pressure of the initial box.
All four rational losses are verified below.
-/

set_option autoImplicit false

namespace Theory.WilsonBootstrap
open Real Filter Topology
noncomputable section

/-- The entries count pairs of lattice slices. -/
abbrev Shape := Fin 4 → ℕ+

def volume (x : Shape) : ℕ := ∏ j, (x j).val
def cube (n : ℕ+) : Shape := fun _ => n
def up (i : Fin 4) (x : Shape) : Shape := fun j => if j = i then 2*x j else x j
def rest (i : Fin 4) (x : Shape) : Shape := fun j => if j = i then x j else 2*x j
def both (x : Shape) : Shape := fun j => 2*x j

theorem volume_pos (x : Shape) : 0 < volume x := Finset.prod_pos fun i _ => (x i).pos

theorem volume_cube (n : ℕ+) : volume (cube n) = n.val ^ 4 := by simp [cube,volume]

theorem volume_up (i : Fin 4) (x : Shape) : volume (up i x) = 2 * volume x := by
  have h (j) : (up i x j).val = (if j = i then 2 else 1) * (x j).val := by
    by_cases a : j = i <;> simp [up,a,PNat.mul_coe]
  simp only [volume,h,Finset.prod_mul_distrib]
  simp

theorem volume_both (x : Shape) : volume (both x) = 16 * volume x := by
  simp [volume,both,PNat.mul_coe,Finset.prod_mul_distrib]

theorem up_rest (i : Fin 4) (x : Shape) : up i (rest i x) = both x := by
  funext j
  by_cases t : j = i <;> simp [up,rest,both,t]

theorem volume_rest (i : Fin 4) (x : Shape) : volume (rest i x) = 8 * volume x := by
  have h := volume_up i (rest i x)
  rw [up_rest,volume_both] at h
  omega

theorem up_both (i : Fin 4) (x : Shape) : up i (both x) = both (up i x) := by
  funext j
  by_cases t : j = i <;> simp [up,both,t]

theorem up_four (x : Shape) : up 3 (up 2 (up 1 (up 0 x))) = both x := by
  funext i
  fin_cases i <;> rfl

theorem two_le (n : ℕ+) : n ≤ 2*n := by
  change n.val ≤ (2*n).val
  rw [PNat.mul_coe]
  change n.val ≤ 2*n.val
  omega

theorem le_up (i : Fin 4) (x : Shape) : x ≤ up i x := by
  intro j
  unfold up
  split
  · exact two_le _
  exact le_rfl

theorem le_rest (i : Fin 4) (x : Shape) : x ≤ rest i x := by
  intro j
  unfold rest
  split
  · exact le_rfl
  exact two_le _

theorem le_both (x : Shape) : x ≤ both x := fun j => two_le _

section
def pressure (Z : Shape → ℝ) (x : Shape) := log (Z x) / volume x

/-- Only these three real-variable properties are used in the propagation
step. The last is the quadratic improvement in one direction. -/
structure Transfer (Z : Shape → ℝ) : Prop where
  pos : ∀ x, 0 < Z x
  decreasing : Antitone (pressure Z)
  improve : ∀ (i : Fin 4) (x : Shape),
    2*((Z (up i x))^2 - Z (up i (up i x))) ≤ ((Z x)^2-Z (up i x))^2

def loss (u v : ℝ) (k : ℕ) := 1 - v/u^k
def defect (Z : Shape → ℝ) (x : Shape) := loss (Z x) (Z (both x)) 16
def axial (Z : Shape → ℝ) (i : Fin 4) (x : Shape) := loss (Z x) (Z (up i x)) 2

variable {Z : Shape → ℝ}

theorem Transfer.bound (t : Transfer Z) {x y : Shape} (a : x ≤ y) {n : ℕ}
    (e : volume y = n * volume x) : Z y ≤ (Z x)^n := by
  have p : (0:ℝ) < volume x := by exact_mod_cast volume_pos x
  have q : (0:ℝ) < volume y := by exact_mod_cast volume_pos y
  apply (log_le_log_iff (t.pos y) (pow_pos (t.pos x) _)).mp
  rw [log_pow]
  have b := (div_le_div_iff₀ q p).mp (t.decreasing a)
  rw [e,Nat.cast_mul] at b
  exact le_of_mul_le_mul_right (b.trans_eq (by ring)) p

theorem loss_mem {u v : ℝ} {n : ℕ} (p : 0 < u) (q : 0 < v) (b : v ≤ u^n) :
    0 ≤ loss u v n ∧ loss u v n < 1 := by
  rw [loss]
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr b),sub_lt_self _ (by positivity)⟩

theorem Transfer.defect_mem (t : Transfer Z) (x : Shape) :
    0 ≤ defect Z x ∧ defect Z x < 1 :=
  loss_mem (t.pos _) (t.pos _) (t.bound (le_both x) (volume_both x))

theorem Transfer.axial_mem (t : Transfer Z) (i : Fin 4) (x : Shape) :
    0 ≤ axial Z i x ∧ axial Z i x < 1 :=
  loss_mem (t.pos _) (t.pos _) (t.bound (le_up i x) (volume_up i x))

end

section
theorem loss_pair {u v w : ℝ} {m n : ℕ} (p : 0 < u) (q : 0 < v) (r : 0 < w)
    (b : v ≤ u^m) (e : w ≤ v^n) :
    loss u w (m*n) ≤ (n:ℝ) * loss u v m + loss v w n := by
  have h : 0 < v/u^m := by positivity
  have a : v/u^m ≤ 1 := (div_le_one (by positivity)).mpr b
  have l : w/v^n ≤ 1 := (div_le_one (by positivity)).mpr e
  have k : w/u^(m*n) = w/v^n * (v/u^m)^n := by rw [pow_mul,div_pow]; field_simp
  have t : 1 + (n:ℝ) * (v/u^m-1) ≤ (v/u^m)^n := by
    have s := one_add_mul_le_pow (show -2 ≤ v/u^m-1 by linarith) n
    rwa [show 1+(v/u^m-1) = v/u^m by ring] at s
  unfold loss
  rw [k]
  linarith only [t,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr
    (pow_le_one₀ h.le a (n := n)))]

theorem loss_shrink {u v w : ℝ} {m n : ℕ} (p : 0 < u) (q : 0 < v) (r : 0 < w)
    (b : v ≤ u^m) : loss v w n ≤ loss u w (m*n) := by
  unfold loss
  rw [pow_mul]
  exact sub_le_sub_left (div_le_div_of_nonneg_left r.le (by positivity)
    (pow_le_pow_left₀ q.le b _)) _

variable {Z : Shape → ℝ}

theorem Transfer.axial_le (t : Transfer Z) (i : Fin 4) (x : Shape) :
    axial Z i x ≤ defect Z x := by
  have u : up i x ≤ both x := by
    intro j
    unfold up both
    split
    · exact le_rfl
    exact two_le _
  have h : volume (both x) = 8 * volume (up i x) := by rw [volume_both,volume_up]; omega
  have b := t.bound u h
  let v := Z (up i x)/(Z x)^2
  have hv : v ≤ 1 := (div_le_one (pow_pos (t.pos _) _)).mpr (t.bound (le_up i x) (volume_up i x))
  have e : v^8 ≤ v := pow_le_of_le_one (div_nonneg (t.pos _).le (sq_nonneg _)) hv (by decide)
  apply sub_le_sub_left
  refine (div_le_div_of_nonneg_right b (pow_nonneg (t.pos _).le _)).trans ?_
  simpa only [v,div_pow,← pow_mul,show 2*8=16 by decide] using e

theorem Transfer.axial_step (t : Transfer Z) (i : Fin 4) (x : Shape) :
    2 * axial Z i (up i x) * (1-axial Z i x)^2 ≤ (axial Z i x)^2 := by
  have p := t.pos x
  have q := t.pos (up i x)
  unfold axial loss
  rw [sub_sub_cancel]
  field_simp
  <;> linarith only [t.improve i x]

end

section
def partialLoss (Z : Shape → ℝ) (x y : Shape) (k : ℕ) :=
  loss (Z (both x)) (Z (both y)) k

variable {Z : Shape → ℝ} {x y : Shape} {k : ℕ}

theorem both_le_both (h : x ≤ y) : both x ≤ both y := by
  intro i
  change (2*x i).val ≤ (2*y i).val
  rw [PNat.mul_coe,PNat.mul_coe]
  exact Nat.mul_le_mul_left _ (h i)

theorem Transfer.partial_bound (t : Transfer Z) (a : x ≤ y) (e : volume y = k * volume x) :
    Z (both y) ≤ (Z (both x))^k := by
  apply t.bound (both_le_both a)
  rw [volume_both,volume_both,e]
  ring

theorem Transfer.incoming (t : Transfer Z) (a : x ≤ y) (e : volume y = k * volume x) (i : Fin 4) :
    axial Z i (rest i y) ≤ (k:ℝ) * defect Z x + partialLoss Z x y k := by
  have b := t.bound (a.trans (le_rest i y)) (n := 8*k) (by rw [volume_rest,e]; ring)
  have u := loss_shrink (t.pos _) (t.pos _) (t.pos (both y)) (n := 2) b
  rw [show 8*k*2 = 16*k by ring] at u
  rw [axial,up_rest]
  exact u.trans (loss_pair (t.pos _) (t.pos _) (t.pos _) (t.bound (le_both x) (volume_both x))
    (t.partial_bound a e))

theorem Transfer.outgoing (t : Transfer Z) (a : x ≤ y) (e : volume y = k * volume x) (i : Fin 4) :
    partialLoss Z x (up i y) (2*k) ≤ 2 * partialLoss Z x y k + axial Z i (both y) := by
  have v := loss_pair (t.pos _) (t.pos _) (t.pos _) (t.partial_bound a e)
    (t.bound (le_up i (both y)) (volume_up i (both y)))
  simpa only [partialLoss,axial,up_both,Nat.cast_ofNat,mul_comm 2 k] using v

theorem Transfer.update (t : Transfer Z) (a : x ≤ y) (e : volume y = k * volume x) (i : Fin 4)
    (h : (k:ℝ)*defect Z x + partialLoss Z x y k < 1) :
    let b := (k:ℝ)*defect Z x + partialLoss Z x y k
    partialLoss Z x (up i y) (2*k) ≤ 2 * partialLoss Z x y k + b^2/(2*(1-b)^2) := by
  let b := (k:ℝ)*defect Z x + partialLoss Z x y k
  have d := t.incoming a e i
  have j := t.axial_step i (rest i y)
  rw [up_rest] at j
  have u := (t.axial_mem i (both y)).1
  have g := (t.axial_mem i (rest i y)).1
  apply (t.outgoing a e i).trans
  apply add_le_add (le_refl _)
  have l : 0 < 1-b := sub_pos.mpr h
  apply (le_div_iff₀ (by positivity : 0 < 2*(1-b)^2)).mpr
  have r := pow_le_pow_left₀ l.le (sub_le_sub_left d 1) 2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r
    (show (0:ℝ) ≤ 2 by norm_num)) u).trans
      ((le_of_eq (by ring : axial Z i (both y) * (2*(1-axial Z i (rest i y))^2) =
        2*axial Z i (both y)*(1-axial Z i (rest i y))^2)).trans
        (j.trans (pow_le_pow_left₀ g d _)))

end

section
/-- One scalar step of the four-direction estimate. -/
theorem fraction_bound {b r d C : ℝ} (u : 0 ≤ b) (v : b ≤ r*d)
    (a : r*d ≤ r/75) (e : r/75 < 1) (c : 0 ≤ C)
    (t : r^2 ≤ C*(2*(1-r/75)^2)) :
    b^2/(2*(1-b)^2) ≤ C*d^2 := by
  have s : 0 < 1-b := sub_pos.mpr ((v.trans a).trans_lt e)
  apply (div_le_iff₀ (by positivity)).mpr
  have j := pow_le_pow_left₀ (sub_nonneg.mpr e.le) (sub_le_sub_left (v.trans a) 1) 2
  have q := mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 2*C*d^2)
  apply (pow_le_pow_left₀ u v 2).trans
  linarith only [q,mul_le_mul_of_nonneg_right t (sq_nonneg d)]

variable {Z : Shape → ℝ} {x y : Shape} {k : ℕ}

theorem Transfer.induct (t : Transfer Z) (a : x ≤ y) (e : volume y = k * volume x) (i : Fin 4)
    (h : defect Z x ≤ 1/75) {A B : ℝ} (u : 0 ≤ A)
    (w : partialLoss Z x y k ≤ A*(defect Z x)^2)
    (p : ((k:ℝ) + A/75)/75 < 1) (q : 0 ≤ B-2*A)
    (v : ((k:ℝ)+A/75)^2 ≤ (B-2*A)*(2*(1-((k:ℝ)+A/75)/75)^2)) :
    partialLoss Z x (up i y) (2*k) ≤ B*(defect Z x)^2 := by
  let b := (k:ℝ)*defect Z x + partialLoss Z x y k
  let r := (k:ℝ)+A/75
  have d := (t.defect_mem x).1
  have g : 0 ≤ b := (t.axial_mem i (rest i y)).1.trans (t.incoming a e i)
  have j : b ≤ r*defect Z x := by
    unfold b r
    linarith only [w,mul_le_mul_of_nonneg_left h (mul_nonneg u d)]
  have f : r*defect Z x ≤ r/75 := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)+A/75)]
  have z := fraction_bound g j f p q v
  apply (t.update a e i ((j.trans f).trans_lt p)).trans
  change 2*partialLoss Z x y k + b^2/(2*(1-b)^2) ≤ _
  linarith only [z,w]

end

/-- Simultaneous doubling from a single ratio. The intermediate
shapes are declared explicitly to make all losses auditable. -/
theorem Transfer.doubling {Z : Shape → ℝ} (t : Transfer Z) {x : Shape}
    (h : defect Z x ≤ 1/75) :
    defect Z (both x) ≤ 299/4 * (defect Z x)^2 := by
  have st : partialLoss Z x x 1 ≤ 0*(defect Z x)^2 := by
    simp [partialLoss,loss,(t.pos (both x)).ne']
  let x₁ := up 0 x
  let x₂ := up 1 x₁
  let x₃ := up 2 x₂
  have a : x ≤ x₁ := le_up _ _
  have b : x ≤ x₂ := a.trans (le_up _ _)
  have c : x ≤ x₃ := b.trans (le_up _ _)
  have e : volume x₁ = 2*1*volume x := by simp [x₁,volume_up]
  have f : volume x₂ = 2*(2*1)*volume x := by rw [show x₂ = up 1 x₁ from rfl,volume_up,e,← mul_assoc]
  have g : volume x₃ = 2*(2*(2*1))*volume x := by
    rw [show x₃ = up 2 x₂ from rfl,volume_up,f,← mul_assoc]
  have v := t.induct (B := 13/25) (k := 1) (le_refl x) (by simp) 0 h (by norm_num) st
    (by norm_num) (by norm_num) (by norm_num)
  have w := t.induct (B := 16/5) a e 1 h (by norm_num) v
    (by norm_num) (by norm_num) (by norm_num)
  have k := t.induct (B := 16) b f 2 h (by norm_num) w
    (by norm_num) (by norm_num) (by norm_num)
  have j := t.induct (B := 299/4) c g 3 h (by norm_num) k
    (by norm_num) (by norm_num) (by norm_num)
  rw [show up 3 x₃ = both x from up_four x] at j
  exact j

section
def iterate : ℕ → Shape → Shape
  | 0,x => x
  | n+1,x => both (iterate n x)

theorem iterate_val (n : ℕ) (x : Shape) (i : Fin 4) :
    (iterate n x i).val = 2^n * (x i).val := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,both,PNat.mul_coe,ih,pow_succ]
    change 2 * _ = _
    ring

theorem iterate_mono {x : Shape} (n : ℕ) : x ≤ iterate n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_both _)

variable {Z : Shape → ℝ} {x : Shape}

theorem Transfer.rate (t : Transfer Z) (h : defect Z x ≤ 1/75) (n : ℕ) :
    299/4 * defect Z (iterate n x) ≤ (299/300)^(2^n) := by
  induction n with
  | zero =>
    rw [iterate,pow_zero,pow_one]
    linarith only [h]
  | succ n ih =>
    have d : defect Z (iterate n x) ≤ 1/75 := by
      have r : (299/300:ℝ)^(2^n) ≤ 299/300 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
      linarith only [ih,r]
    have v := mul_nonneg (by norm_num : (0:ℝ) ≤ 299/4) (t.defect_mem (iterate n x)).1
    rw [iterate,pow_succ,pow_mul]
    linarith only [pow_le_pow_left₀ v ih 2,t.doubling d]

theorem Transfer.dyadic (t : Transfer Z) (h : defect Z x ≤ 1/75) (n : ℕ) :
    defect Z (iterate n x) ≤ (4/299)*(299/300)^(2^n) := by
  linarith only [t.rate h n]

end

theorem Transfer.ratio_between {Z : Shape → ℝ} (t : Transfer Z) {x y : Shape}
    (a : x ≤ y) (b : y ≤ both x) :
    Z (both (both x))/(Z x)^256 ≤ Z (both y)/(Z y)^16 := by
  have r := t.pos x
  have s := t.pos (both (both x))
  have u := t.pos y
  have w := t.pos (both y)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    log_pow,log_pow]
  have k (z : Shape) : log (Z z) = (volume z:ℝ) * pressure Z z := by
    have p : (0:ℝ) < volume z := by exact_mod_cast volume_pos z
    rw [pressure,mul_div_cancel₀ _ p.ne']
  rw [k,k,k,k,volume_both,volume_both,volume_both]
  push_cast
  have m : (volume y:ℝ) ≤ 16 * volume x := by
    have v : volume y ≤ volume (both x) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => show (y j).val ≤ (both x j).val from b j)
    rw [volume_both] at v
    exact_mod_cast v
  have c := t.decreasing (both_le_both b)
  have d := t.decreasing a
  have v := t.decreasing (le_both y)
  have p := Nat.cast_nonneg (α := ℝ) (volume x)
  linarith only [mul_le_mul_of_nonneg_left c p,mul_le_mul_of_nonneg_left d p,
    mul_le_mul_of_nonneg_right m (sub_nonneg.mpr v)]

theorem Transfer.between {Z : Shape → ℝ} (t : Transfer Z) {x y : Shape}
    (a : x ≤ y) (b : y ≤ both x) :
    defect Z y ≤ 16 * defect Z x + defect Z (both x) := by
  have e := loss_pair (t.pos _) (t.pos _) (t.pos _)
    (t.bound (le_both x) (volume_both x)) (t.bound (le_both (both x)) (volume_both _))
  rw [Nat.cast_ofNat] at e
  exact (sub_le_sub_left (t.ratio_between a b) 1).trans e

theorem bracket {n m : ℕ+} (a : n ≤ m) :
    ∃ j : ℕ, iterate j (cube n) ≤ cube m ∧ cube m ≤ both (iterate j (cube n)) ∧
      (m.val:ℝ) < 2*(2:ℝ)^j*n.val := by
  have h : (0:ℝ) < n.val := by exact_mod_cast n.pos
  have t : (n.val:ℝ) ≤ m.val := by exact_mod_cast (show n.val ≤ m.val from a)
  obtain ⟨j,u,v⟩ := exists_nat_pow_near ((one_le_div h).mpr t) (show (1:ℝ) < 2 by norm_num)
  have r := (le_div_iff₀ h).mp u
  have s := (div_lt_iff₀ h).mp v
  rw [pow_succ',mul_assoc] at s
  refine ⟨j,?_,?_,by linarith only [s]⟩
  · intro i
    change (iterate j (cube n) i).val ≤ m.val
    rw [iterate_val]
    exact_mod_cast r
  · intro i
    change m.val ≤ (2 * iterate j (cube n) i).val
    rw [PNat.mul_coe,iterate_val]
    change m.val ≤ 2*(2^j*n.val)
    exact_mod_cast s.le

theorem Transfer.cube_estimate {Z : Shape → ℝ} (t : Transfer Z) {n m : ℕ+}
    (h : defect Z (cube n) ≤ 1/75) (a : n ≤ m) :
    ∃ j : ℕ, (m.val:ℝ) < 2*(2:ℝ)^j*n.val ∧ defect Z (cube m) ≤ (299/300)^(2^j) := by
  obtain ⟨j,u,v,e⟩ := bracket a
  have b := t.between u v
  have s := t.dyadic h j
  have r := t.dyadic h (j+1)
  rw [iterate] at r
  have f : (299/300:ℝ)^(2^(j+1)) ≤ (299/300)^(2^j) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [pow_succ]; omega)
  refine ⟨j,e,?_⟩
  linarith only [b,s,r,f,show 0 ≤ (299/300:ℝ)^(2^j) by positivity]

def exponent := Real.log (300/299)

theorem exponent_pos : 0 < exponent := Real.log_pos (by norm_num)

theorem Transfer.exponential {Z : Shape → ℝ} (t : Transfer Z) {n m : ℕ+}
    (h : defect Z (cube n) ≤ 1/75) (a : n ≤ m) (i : Fin 4) :
    axial Z i (cube m) ≤ Real.exp (-exponent * m.val / (2*n.val)) := by
  obtain ⟨j,u,v⟩ := t.cube_estimate h a
  apply ((t.axial_le i _).trans v).trans
  have g : (299/300:ℝ) = Real.exp (-exponent) := by
    rw [Real.exp_neg,exponent,Real.exp_log (by norm_num : (0:ℝ) < 300/299)]
    norm_num
  rw [g,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_pow,Nat.cast_ofNat]
  have p : (0:ℝ) < n.val := by exact_mod_cast n.pos
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*n.val)).mpr
  linarith only [mul_le_mul_of_nonneg_left u.le exponent_pos.le]

end
end Theory.WilsonBootstrap
