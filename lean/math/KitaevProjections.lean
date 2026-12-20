import math.KitaevLimit

/-!
# Vacuum projections on a periodic chain

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Order`, `Shift`, `Cells`, `Pair`, `OpenChain`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
noncomputable section

/-! ### Projection and order estimates in a unital C*-algebra -/

section Order

variable {A : Type*} [CStarAlgebra A]
variable {p q r x y : A}

theorem pm (hp : IsStarProjection p) : p * p = p := hp.isIdempotentElem.eq

theorem ps (hp : IsStarProjection p) : star p = p := hp.isSelfAdjoint

theorem pn (hp : IsStarProjection p) : ‖p‖ ≤ 1 := hp.norm_le _

variable [PartialOrder A] [StarOrderedRing A]

theorem pmL (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ≤ q) :
    p * q = p := (hp.le_iff_mul_eq_left hq).mp h

theorem pmR (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ≤ q) :
    q * p = p := (hp.le_iff_mul_eq_right hq).mp h

theorem same_le (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p * q = p) :
    p ≤ q := (hp.le_iff_mul_eq_left hq).mpr h

theorem flip_sup (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ≤ q) :
    IsStarProjection (q-p) := by
  refine ⟨?_, hq.isSelfAdjoint.sub hp.isSelfAdjoint⟩
  show (q-p)*(q-p) = q-p
  rw [sub_mul, mul_sub, mul_sub, pm hp, pm hq, pmL hp hq h, pmR hp hq h]
  abel

omit [PartialOrder A] [StarOrderedRing A] in
theorem pn_mul (hp : IsStarProjection p) (x : A) : ‖p * x‖ ≤ ‖x‖ :=
  (norm_mul_le p x).trans (mul_le_of_le_one_left (norm_nonneg _) (pn hp))

omit [PartialOrder A] [StarOrderedRing A] in
theorem mul_pn (x : A) (hp : IsStarProjection p) : ‖x * p‖ ≤ ‖x‖ :=
  (norm_mul_le x p).trans (mul_le_of_le_one_right (norm_nonneg _) (pn hp))

theorem leR (hx : IsSelfAdjoint x) {b : ℝ} (h : ‖x‖ ≤ b) : x ≤ b • (1 : A) := by
  have k := hx.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at k
  exact k.trans (smul_le_smul_of_nonneg_right h zero_le_one)

theorem leP (hx : IsSelfAdjoint x) (hp : IsStarProjection p)
    (e : x * p = x) {b : ℝ} (h : ‖x‖ ≤ b) : x ≤ b • p := by
  have a : p * x = x := by simpa only [star_mul, ps hp, hx.star_eq] using congrArg star e
  have k := star_left_conjugate_le_conjugate (leR hx h) p
  rwa [ps hp, a, e, mul_smul_comm, mul_one, smul_mul_assoc, pm hp] at k

omit [PartialOrder A] [StarOrderedRing A] in
theorem ppsum (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ‖p+q‖ * ‖p+q‖ ≤ ‖p+q‖ + 2 * ‖p*q‖ := by
  have h : ‖q*p‖ = ‖p*q‖ := by
    simpa only [star_mul, ps hp, ps hq] using norm_star (p*q)
  rw [← CStarRing.norm_star_mul_self, star_add, ps hp, ps hq,
    show (p+q)*(p+q) = p+q+(p*q+q*p) by
      rw [add_mul, mul_add, mul_add, pm hp, pm hq]; abel]
  exact (norm_add_le ..).trans (add_le_add le_rfl ((norm_add_le ..).trans (by rw [h,two_mul])))

omit [PartialOrder A] [StarOrderedRing A] in
theorem ppbound (hp : IsStarProjection p) (hq : IsStarProjection q) {d : ℝ}
    (h : ‖p*q‖ ≤ d) : ‖p+q‖ ≤ 1+2*d := by
  nlinarith [ppsum hp hq, sq_nonneg (‖p+q‖ - 1)]

end Order

section Two
variable {A : Type*} [CStarAlgebra A] {p q : A} {d : ℝ}

/-- Orthogonalize the first projection against the second one. -/
def unionP (p q : A) (d : ℝ) : A := q + (1-d)⁻¹ • ((1-q)*p*(1-q))

theorem u_acts (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p*q*p = d • p) (hd : d < 1) :
    unionP p q d * p = p ∧ unionP p q d * q = q := by
  have a : (1-q)*p*(1-q)*p = (1-d) • ((1-q)*p) := by
    rw [mul_assoc (1-q) p (1-q), mul_assoc, mul_sub, mul_one, sub_mul p,
      pm hp, h, sub_smul, one_smul, mul_sub, mul_smul_comm]
  have b : (1-q)*q = 0 := by rw [sub_mul, one_mul, pm hq, sub_self]
  constructor
  · rw [unionP, add_mul, smul_mul_assoc, a, inv_smul_smul₀ (sub_pos.mpr hd).ne',
      sub_mul, one_mul]
    abel
  · rw [unionP, add_mul, smul_mul_assoc, mul_assoc _ (1-q) q, b, mul_zero,
      smul_zero, add_zero, pm hq]

theorem u_factor {x : A} (hx : x * p = p) (hy : x * q = q) (d : ℝ) :
    x * unionP p q d = unionP p q d := by
  rw [unionP, mul_add, hy, mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_sub x,
    mul_one, hy, sub_mul, hx, sub_mul (1:A), one_mul]

theorem u_proj (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p*q*p = d • p) (hd : d < 1) : IsStarProjection (unionP p q d) := by
  obtain ⟨a,b⟩ := u_acts hp hq h hd
  refine ⟨u_factor a b d, ?_⟩
  rw [isSelfAdjoint_iff, unionP, star_add, star_smul, star_trivial ((1-d)⁻¹), star_mul, star_mul,
    star_sub, star_one, ps hp, ps hq, mul_assoc]

theorem u_zero {x : A} (hx : x * p = 0) (hy : x * q = 0) (d : ℝ) :
    x * unionP p q d = 0 := by
  rw [unionP, mul_add, hy, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    mul_sub x, mul_one, hy, sub_zero, hx, zero_mul, smul_zero, add_zero]

theorem invsmall (_hd : 0 ≤ d) (hd' : d ≤ 1/2) : ‖(1-d)⁻¹‖ ≤ 2 := by
  have e : 0 < 1-d := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr e), inv_le_iff_one_le_mul₀ e]
  linarith

theorem u_small {x : A} {b : ℝ} (hq : IsStarProjection q) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hp' : ‖x*p‖ ≤ b) (hq' : ‖x*q‖ ≤ b) (hp : IsStarProjection p) :
    ‖x * unionP p q d‖ ≤ 5*b := by
  rw [unionP, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    mul_sub x, mul_one, sub_mul]
  have ha := (mul_pn (x*q) hp).trans hq'
  have hb := (norm_sub_le (x*p) (x*q*p)).trans (add_le_add hp' ha)
  apply (norm_add_le ..).trans
  rw [norm_smul]
  apply (add_le_add hq' (mul_le_mul (invsmall hd hd')
    ((mul_pn _ hq.one_sub).trans hb) (norm_nonneg _) (by norm_num))).trans
  linarith

theorem pqp_norm (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p*q*p = d • p) (hd : 0 ≤ d) {b : ℝ} (hb : d ≤ b^2) (hb' : 0 ≤ b) :
    ‖p*q‖ ≤ b := by
  have f : ‖p*q‖ * ‖p*q‖ ≤ d := by
    rw [← CStarRing.norm_self_mul_star, star_mul, ps hp, ps hq, ← mul_assoc,
      mul_assoc p q q, pm hq, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd (pn hp)
  nlinarith [norm_nonneg (p*q)]

end Two

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Periodic translations and interval notation -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ}

structure Shift (N : ℕ) (A : Type*) [CStarAlgebra A] where
  t : ℤ → A ≃⋆ₐ[ℂ] A
  zero : ∀ x : A, t 0 x = x
  add : ∀ (a b : ℤ) (x : A), t a (t b x) = t (a+b) x
  period : ∀ {a b : ℤ}, Int.ModEq N a b → ∀ x : A, t a x = t b x

namespace Shift
variable (T : Shift N A)

def S (x : A) := ∑ j ∈ Finset.range N, T.t (j : ℤ) x

@[simp] theorem t0 (x : A) : T.t 0 x = x := T.zero x
@[simp] theorem tn (x : A) : T.t N x = x := by
  rw [T.period (b := 0) (by simp [Int.ModEq]), t0]

theorem tcomm (a b : ℤ) (x : A) : T.t a (T.t b x) = T.t b (T.t a x) := by
  rw [T.add, T.add, add_comm]

@[simp] theorem norm_t (i : ℤ) (x : A) : ‖T.t i x‖ = ‖x‖ :=
  StarAlgEquiv.norm_map _ _

@[simp] theorem t_real (i : ℤ) (c : ℝ) (x : A) :
    T.t i (c • x) = c • T.t i x := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem t_mono [PartialOrder A] [StarOrderedRing A] (i : ℤ) :
    Monotone (T.t i) := by
  intro x y h
  obtain ⟨w,hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
  rw [← sub_nonneg, ← map_sub, hw, map_mul, map_star]
  exact star_mul_self_nonneg _

theorem S_mono [PartialOrder A] [StarOrderedRing A] {x y : A} (h : x ≤ y) :
    T.S x ≤ T.S y :=
  Finset.sum_le_sum (fun i _ => T.t_mono i h)

@[simp] theorem S_zero : T.S 0 = 0 := by simp [S]

@[simp] theorem S_one : T.S 1 = (N : ℝ) • (1 : A) := by rw [Nat.cast_smul_eq_nsmul]; simp [S]

theorem S_add (x y : A) : T.S (x+y) = T.S x + T.S y := by
  simp [S, Finset.sum_add_distrib]

theorem S_sub (x y : A) : T.S (x-y) = T.S x - T.S y := by
  simp [S, Finset.sum_sub_distrib]

theorem S_real (c : ℝ) (x : A) : T.S (c • x) = c • T.S x := by
  simp [S, Finset.smul_sum]

theorem S_norm (x : A) : ‖T.S x‖ ≤ N * ‖x‖ := by
  apply (norm_sum_le ..).trans
  simp

theorem S_step (x : A) : T.S (T.t 1 x) = T.S x := by
  have a := (Finset.sum_range_succ (fun j : ℕ => T.t (j : ℤ) x) N).symm.trans
    (Finset.sum_range_succ' (fun j : ℕ => T.t (j : ℤ) x) N)
  simp only [tn, Int.natCast_add, Int.natCast_one, Int.natCast_zero, t0,
    add_left_inj] at a
  simpa only [S, T.add] using a.symm

@[simp] theorem S_t (i : ℤ) (x : A) : T.S (T.t i x) = T.S x := by
  induction i using Int.induction_on with
  | zero => rw [t0]
  | succ n ih => rw [add_comm, ← T.add, S_step, ih]
  | pred n ih =>
    rw [← T.S_step (T.t _ x), T.add, add_sub_cancel, ih]

@[simp] theorem t_S (i : ℤ) (x : A) : T.t i (T.S x) = T.S x := by
  calc
    _ = T.S (T.t i x) := by simp only [S, map_sum]; exact Finset.sum_congr rfl fun j _ => T.tcomm i j x
    _ = _ := T.S_t _ _

theorem S_fixed {x : A} (h : ∀ i : ℤ, T.t i x = x) :
    T.S x = (N : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul]; simp [S, h]

end Shift

theorem mod_ident {a b : ℤ} (h : Int.ModEq N a b) (h₁ : a < b + N)
    (h₂ : b < a + N) : a = b := by
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp h) (by omega)
  omega

theorem mod_ne {a b : ℤ} (h₁ : a < b) (h₂ : b < a + N) :
    ¬ Int.ModEq N a b := fun h => by
  have := mod_ident h (by omega) h₂
  omega

def inside (N : ℕ) (a : ℤ) (n : ℕ) (i : ℤ) : Prop :=
  ∃ j : ℤ, a ≤ j ∧ j < a+n ∧ Int.ModEq N i j

theorem inside_of {a i : ℤ} {n : ℕ} (h : a ≤ i) (g : i < a + n) :
    inside N a n i := ⟨i,h,g,Int.ModEq.refl _⟩

theorem inside_mono {a b i : ℤ} {n m : ℕ} (h : b ≤ a) (g : a + n ≤ b + m)
    (e : inside N a n i) : inside N b m i := by
  obtain ⟨j, hj, hk, he⟩ := e
  exact ⟨j, h.trans hj, hk.trans_le g, he⟩

theorem out_after {a i : ℤ} {n : ℕ} (h : a+n ≤ i) (g : i < a+N) :
    ¬ inside N a n i := by
  rintro ⟨j, hj, hk, he⟩
  exact (mod_ne (N := N) (show j < i by omega) (by omega)) he.symm

theorem out_before {a i : ℤ} {n : ℕ} (h : i < a) (g : a+n ≤ i+N) :
    ¬ inside N a n i := by
  rintro ⟨j, hj, hk, he⟩
  exact (mod_ne (N := N) (show i < j by omega) (by omega)) he

theorem inside_full [NeZero N] {a i : ℤ} : inside N a N i := by
  have hn : 0 < (N : ℤ) := by exact_mod_cast (NeZero.pos N)
  have lo := Int.emod_nonneg (i-a) hn.ne'
  have hi := Int.emod_lt_of_pos (i-a) hn
  refine ⟨a+(i-a)%N, by omega, by omega, ?_⟩
  have e : Int.ModEq N (i-a) ((i-a)%N) := by simp [Int.ModEq]
  simpa using e.add_left a

theorem inside_shift (d : ℤ) {a i : ℤ} {n : ℕ} :
    inside N (d+a) n i ↔ inside N a n (i-d) := by
  constructor
  · rintro ⟨j, hj, hk, he⟩
    exact ⟨j-d, by omega, by omega, he.sub_right d⟩
  · rintro ⟨j, hj, hk, he⟩
    exact ⟨d+j, by omega, by omega, by simpa using he.add_left d⟩

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Products of commuting translates of a projection -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

structure Cells (T : Shift N A) where
  e : ℤ → A
  proj : ∀ i : ℤ, IsStarProjection (e i)
  com : ∀ i j, Commute (e i) (e j)
  shift : ∀ i j, T.t i (e j) = e (i+j)

namespace Cells

variable (C : Cells T)

def V (i : ℤ) : ℕ → A
  | 0 => 1
  | n+1 => V i n * C.e (i+n)

@[simp] theorem V0 (i : ℤ) : C.V i 0 = 1 := rfl
@[simp] theorem V1 (i : ℤ) : C.V i 1 = C.e i := by simp [V]
theorem VS (i : ℤ) (n : ℕ) : C.V i (n+1) = C.V i n * C.e (i+n) := rfl

theorem Vadd (i : ℤ) (n m : ℕ) : C.V i (n+m) = C.V i n * C.V (i+n) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, VS, ih, C.VS (i+n), Nat.cast_add, add_assoc, mul_assoc]

theorem VF (i : ℤ) (n : ℕ) : C.V i (n+1) = C.e i * C.V (i+1) n := by
  rw [Nat.add_comm, Vadd, V1, Nat.cast_one]

theorem period {i j : ℤ} (h : Int.ModEq N i j) : C.e i = C.e j := by
  simpa [C.shift] using T.period h (C.e 0)

theorem shiftV (d i : ℤ) (n : ℕ) : T.t d (C.V i n) = C.V (d+i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [VS, map_mul, ih, shift, C.VS (d+i), add_assoc]

theorem Vcom {x : A} {i : ℤ} {n : ℕ}
    (h : ∀ j : ℤ, i ≤ j → j < i+n → Commute (C.e j) x) :
    Commute (C.V i n) x := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih => exact (ih (fun j hj hk => h j hj (by omega))).mul_left (h (i+n) (by omega) (by omega))

theorem comV (i : ℤ) (n : ℕ) (j : ℤ) : Commute (C.V i n) (C.e j) :=
  C.Vcom (fun k _ _ => C.com k j)

theorem comVV (i : ℤ) (n : ℕ) (j : ℤ) (m : ℕ) : Commute (C.V i n) (C.V j m) :=
  C.Vcom (fun _ _ _ => (C.comV _ _ _).symm)

theorem vP (i : ℤ) (n : ℕ) : IsStarProjection (C.V i n) := by
  induction n with
  | zero => exact .one _
  | succ n ih => exact ih.mul (C.proj _) (C.comV ..)

theorem absorb {i j : ℤ} {n : ℕ} (ha : i ≤ j) (hb : j < i+n) :
    C.V i n * C.e j = C.V i n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [VS, mul_assoc]
    by_cases h : j = i+n
    · rw [h, pm (C.proj _)]
    · rw [(C.com _ j).eq, ← mul_assoc, ih (by omega)]

theorem absorb_mod {i j : ℤ} {n : ℕ} (h : inside N i n j) :
    C.V i n * C.e j = C.V i n := by
  obtain ⟨k,hk,hk',he⟩ := h
  rw [C.period he, C.absorb hk hk']

theorem absorbV {i j : ℤ} {n m : ℕ}
    (h : ∀ k : ℤ, j ≤ k → k < j+m → inside N i n k) :
    C.V i n * C.V j m = C.V i n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [VS, ← mul_assoc, ih (fun k hk hk' => h k hk (by omega)),
      C.absorb_mod (h _ (by omega) (by omega))]

theorem v_full_unique [NeZero N] {i j : ℤ} {n m : ℕ} (hn : N ≤ n) (hm : N ≤ m) :
    C.V i n = C.V j m := by
  have h (a : ℤ) (b : ℤ) (u v : ℕ) (hu : N ≤ u) : C.V a u * C.V b v = C.V a u :=
    C.absorbV fun k _ _ => inside_mono (a := a) le_rfl (by omega) inside_full
  exact (h i j n m hn).symm.trans ((C.comVV ..).eq.trans (h j i m n hm))

def vac := C.V 0 N

theorem vP_all : IsStarProjection C.vac := C.vP 0 N

theorem v_full [NeZero N] (i : ℤ) {n : ℕ} (hn : N ≤ n) : C.V i n = C.vac :=
  C.v_full_unique hn le_rfl

@[simp] theorem svac [NeZero N] (i : ℤ) : T.t i C.vac = C.vac := by
  rw [vac, shiftV]
  exact C.v_full_unique le_rfl le_rfl

variable [PartialOrder A] [StarOrderedRing A]

theorem v_le {i j : ℤ} {n m : ℕ} (a : i ≤ j) (b : j+m ≤ i+n) :
    C.V i n ≤ C.V j m :=
  same_le (C.vP ..) (C.vP ..) (C.absorbV fun _ hk hl => inside_of (a.trans hk) (hl.trans_le b))

theorem v_le_e {i j : ℤ} {n : ℕ} (a : i ≤ j) (b : j < i+n) :
    C.V i n ≤ C.e j :=
  same_le (C.vP ..) (C.proj _) (C.absorb a b)

theorem vac_le [NeZero N] (i : ℤ) (n : ℕ) : C.vac ≤ C.V i n :=
  same_le C.vP_all (C.vP ..) (C.absorbV fun _ _ _ => inside_full)

end Cells

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### The two families of elementary vacuum projections -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

/-- p is the empty-site test and q is the aligned-bond test. -/
structure Pair (T : Shift N A) where
  p : Cells T
  q : Cells T
  far : ∀ i j, ¬ Int.ModEq N i j → ¬ Int.ModEq N i (j+1) → Commute (p.e i) (q.e j)
  half : ∀ j, p.e (j+1) * q.e j * p.e (j+1) = (1/2 : ℝ) • p.e (j+1)
  half' : ∀ j, q.e j * p.e j * q.e j = (1/2 : ℝ) • q.e j
  flip₀ : ∀ j, ((2:ℝ) • p.e j-1)*q.e j =
    (1-q.e j)*((2:ℝ) • p.e j-1)
  flip₁ : ∀ j, ((2:ℝ) • p.e (j+1)-1)*q.e j =
    (1-q.e j)*((2:ℝ) • p.e (j+1)-1)
  twist : p.vac * q.vac = 0

namespace Pair
variable (C : Pair T)

theorem distant {i j : ℤ} (a : i < j) (b : j+1 < i+N) :
    Commute (C.p.e i) (C.q.e j) :=
  C.far i j (mod_ne a (by omega)) (mod_ne (by omega) b)

theorem behind {i j : ℤ} (a : j+1 < i) (b : i < j+N) :
    Commute (C.p.e i) (C.q.e j) :=
  C.far i j (mod_ne (by omega) b ∘ Int.ModEq.symm) (mod_ne a (by omega) ∘ Int.ModEq.symm)

theorem right_com (a : ℤ) {n : ℕ} (h : n+1 < N) :
    Commute (C.q.V a n) (C.p.e (a+n+1)) :=
  C.q.Vcom fun j hj hk => (C.behind (by omega) (by omega)).symm

/-- The two product subspaces have exponentially small overlap on an interval. -/
theorem pinch (a : ℤ) {n m : ℕ} (hm : m < N) (hn : m+1 ≤ n) :
    C.p.V a n * C.q.V a m * C.p.V a n = (1/2 : ℝ)^m • C.p.V a n := by
  induction m with
  | zero => rw [Cells.V0, mul_one, pm (C.p.vP ..), pow_zero, one_smul]
  | succ m ih =>
    let z := C.p.V a n
    let e := C.p.e (a+m+1)
    let f := C.q.V a m
    let u := C.q.e (a+m)
    have t : z * e = z := C.p.absorb (by omega) (by omega)
    have v : e * z = z := (C.p.comV a n (a+m+1)).eq.symm.trans t
    have w : z*f*e = z*f := by
      rw [mul_assoc, (C.right_com a hm).eq, ← mul_assoc, t]
    rw [Cells.VS]
    calc
      _ = z*f*u*z := by simp only [z, f, u, mul_assoc]
      _ = z*f*e*u*(e*z) := by rw [w,v]
      _ = z*f*(e*u*e)*z := by simp only [mul_assoc]
      _ = _ := by
        have he : e*u*e=(1/2 : ℝ) • e := C.half _
        have h0 : z*f*z = (1/2 : ℝ)^m • z := ih (by omega) (by omega)
        rw [he, mul_smul_comm, w, smul_mul_assoc, h0, smul_smul, pow_succ', show z=C.p.V a n from rfl]

variable [NeZero N]

def overlap (N n : ℕ) : ℝ := if n < N then (1/2:ℝ)^n else 0

theorem pinch_all (a : ℤ) (n : ℕ) :
    C.p.V a (n+1) * C.q.V a n * C.p.V a (n+1) =
      overlap N n • C.p.V a (n+1) := by
  rw [overlap]
  split_ifs with h
  · exact C.pinch _ h le_rfl
  · rw [C.p.v_full _ (by omega : N ≤ n+1), C.q.v_full _ (by omega : N ≤ n),
      C.twist, zero_mul, zero_smul]

omit [NeZero N] in
theorem overlap_le {n k : ℕ} (hk : k ≤ n) : overlap N n ≤ (1/2 : ℝ)^k := by
  rw [overlap]
  split
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  · positivity

theorem ov0 (N n : ℕ) : 0 ≤ overlap N n := by unfold overlap; split <;> positivity

theorem ov1 (N : ℕ) {n : ℕ} (hn : 1 ≤ n) : overlap N n ≤ 1/2 := by
  simpa using (overlap_le (N := N) hn)

def W (a : ℤ) (n : ℕ) := unionP (C.p.V a (n+1)) (C.q.V a n) (overlap N n)
def D (a : ℤ) (n : ℕ) := 1 - C.W a n

theorem wP (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : IsStarProjection (C.W a n) :=
  u_proj (C.p.vP ..) (C.q.vP ..) (C.pinch_all a n) (lt_of_le_of_lt (ov1 N hn) (by norm_num))

theorem dP (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : IsStarProjection (C.D a n) := (C.wP a hn).one_sub

theorem wacts (a : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    C.W a n * C.p.V a (n+1) = C.p.V a (n+1) ∧ C.W a n * C.q.V a n = C.q.V a n :=
  u_acts (C.p.vP ..) (C.q.vP ..) (C.pinch_all a n) (lt_of_le_of_lt (ov1 N hn) (by norm_num))

theorem w_shift (i a : ℤ) (n : ℕ) : T.t i (C.W a n) = C.W (i+a) n := by
  simp only [W, unionP, map_add, map_mul, map_sub, map_one, Shift.t_real, Cells.shiftV]

theorem d_shift (i a : ℤ) (n : ℕ) : T.t i (C.D a n) = C.D (i+a) n := by
  rw [D, D, map_sub, map_one, C.w_shift]

def groundP := C.q.vac + C.p.vac

theorem wfull (a : ℤ) {n : ℕ} (hn : N ≤ n) : C.W a n = C.groundP := by
  have u : C.q.vac * C.p.vac = 0 := by
    simpa only [star_mul, ps C.q.vP_all, ps C.p.vP_all, star_zero] using congrArg star C.twist
  rw [W, C.p.v_full _ (by omega : N ≤ n+1), C.q.v_full _ hn, unionP, overlap,
    if_neg (by omega), sub_zero, inv_one, one_smul, sub_mul, one_mul, u, sub_zero,
    mul_sub, mul_one, C.twist, sub_zero]
  rfl

theorem gp : IsStarProjection C.groundP := by
  rw [← C.wfull 0 (n := N) le_rfl]
  exact C.wP _ (NeZero.pos N)

theorem g_shift (a : ℤ) : T.t a C.groundP = C.groundP := by
  simp [groundP]

variable [PartialOrder A] [StarOrderedRing A]

theorem wq (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : C.q.V a n ≤ C.W a n :=
  ((C.q.vP ..).le_iff_mul_eq_right (C.wP a hn)).mpr (C.wacts a hn).2

theorem wp (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : C.p.V a (n+1) ≤ C.W a n :=
  ((C.p.vP ..).le_iff_mul_eq_right (C.wP a hn)).mpr (C.wacts a hn).1

theorem w_le {a b : ℤ} {n m : ℕ} (h : 1 ≤ m) (f : a ≤ b) (g : b+m ≤ a+n) :
    C.W a n ≤ C.W b m := by
  apply ((C.wP a (by omega : 1 ≤ n)).le_iff_mul_eq_right (C.wP b h)).mpr
  exact u_factor (pmR (C.p.vP ..) (C.wP b h)
    ((C.p.v_le f (by omega)).trans (C.wp b h)))
    (pmR (C.q.vP ..) (C.wP b h) ((C.q.v_le f g).trans (C.wq b h))) _

theorem d_le {a b : ℤ} {n m : ℕ} (h : 1 ≤ m) (f : a ≤ b) (g : b+m ≤ a+n) :
    C.D b m ≤ C.D a n := sub_le_sub_left (C.w_le h f g) _

theorem g_le (a : ℤ) {n : ℕ} (h : 1 ≤ n) : C.groundP ≤ C.W a n := by
  rw [← C.wfull a (show N ≤ N+n by omega)]
  exact C.w_le h le_rfl (by omega)

theorem kill (a : ℤ) {n : ℕ} (h : 1 ≤ n) : C.D a n * C.groundP = 0 := by
  rw [D, sub_mul, one_mul, pmR C.gp (C.wP a h) (C.g_le a h), sub_self]

theorem kill_p (a : ℤ) {n : ℕ} (h : 1 ≤ n) : C.D a n * C.p.V a (n+1) = 0 := by
  rw [D, sub_mul, one_mul, (C.wacts a h).1, sub_self]

theorem kill_q (a : ℤ) {n : ℕ} (h : 1 ≤ n) : C.D a n * C.q.V a n = 0 := by
  rw [D, sub_mul, one_mul, (C.wacts a h).2, sub_self]

theorem p_q {a b i : ℤ} {n m k : ℕ} (u : a ≤ i) (v : i + 2*k + 1 ≤ a + n)
    (w : b ≤ i) (x : i + 2*k ≤ b + m) (hk : 2*k < N) :
    ‖C.p.V a n * C.q.V b m‖ ≤ (1/2:ℝ)^k := by
  let e := C.p.V i (2*k+1)
  let f := C.q.V i (2*k)
  have hp : C.p.V a n * e = C.p.V a n :=
    pmL (C.p.vP ..) (C.p.vP ..) (C.p.v_le u (by omega))
  have hq : f * C.q.V b m = C.q.V b m :=
    pmR (C.q.vP ..) (C.q.vP ..) (C.q.v_le w (by omega))
  have he : ‖e*f‖ ≤ (1/2:ℝ)^k :=
    pqp_norm (C.p.vP ..) (C.q.vP ..) (C.pinch i hk le_rfl)
      (by positivity) (by rw [Nat.mul_comm, pow_mul]) (by positivity)
  calc
    _ = ‖C.p.V a n * (e*f) * C.q.V b m‖ := by rw [← mul_assoc, hp, mul_assoc, hq]
    _ ≤ _ := (mul_pn _ (C.q.vP ..)).trans ((pn_mul (C.p.vP ..) _).trans he)

theorem d_sum (a : ℤ) (n : ℕ) : T.S (C.D a n) = T.S (C.D 0 n) := by
  simpa only [C.d_shift, add_zero] using T.S_t a (C.D 0 n)

end Pair

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Local estimates for the anchored open chain -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

section Project
variable {p q x y : A}

theorem negL (h : Commute x y) : Commute (1-x) y := (Commute.one_left _).sub_left h
theorem negR (h : Commute x y) : Commute x (1-y) := (Commute.one_right _).sub_right h
theorem negLR (h : Commute x y) : Commute (1-x) (1-y) := negL (negR h)

theorem sand (hp : IsStarProjection p) (h : Commute p x) :
    star p * x * p = p*x := by rw [ps hp, h.symm.right_comm, pm hp]

variable [PartialOrder A] [StarOrderedRing A]

theorem mul_ord (hp : IsStarProjection p) (h : Commute p x) (k : Commute p y) (le : x ≤ y) :
    p*x ≤ p*y := by simpa only [sand hp h, sand hp k] using star_left_conjugate_le_conjugate le p

theorem mul_ord' (hp : IsStarProjection p) (h : Commute x p) (k : Commute y p) (le : x ≤ y) :
    x*p ≤ y*p := by rw [h.eq,k.eq]; exact mul_ord hp h.symm k.symm le

theorem ord_self (hp : IsStarProjection p) (h : Commute p x) (hx : 0 ≤ x) :
    p*x ≤ x := by
  simpa only [sub_mul, one_mul, sub_nonneg] using (negL h).mul_nonneg hp.one_sub.nonneg hx

end Project

namespace Pair
variable (C : Pair T)

def h0 (i : ℤ) : A := (1-C.p.e i)*(1-C.q.e (i+1))

def H (a : ℤ) (n : ℕ) := ∑ j ∈ Finset.range n, C.h0 (a+j)

/-- The first bond of this interval is always enabled. -/
def pinned (a : ℤ) (n : ℕ) := (1-C.q.e a) + C.H a (n-1)

@[simp] theorem H0 (a : ℤ) : C.H a 0 = 0 := by simp [H]

theorem Hs (a : ℤ) (n : ℕ) :
    C.H a (n+1) = C.H a n + C.h0 (a+n) := by rw [H, H, Finset.sum_range_succ]

theorem Ha (a : ℤ) (m n : ℕ) :
    C.H a (m+n) = C.H a m + C.H (a+m) n := by
  simp only [H, Finset.sum_range_add, Nat.cast_add, add_assoc]

theorem Hf (a : ℤ) (n : ℕ) :
    C.H a (n+1) = C.h0 a + C.H (a+1) n := by
  rw [Nat.add_comm, Ha]
  simp [H]

theorem ph_add (a : ℤ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    C.pinned a (m+n) = C.pinned a m + C.H (a+m-1) n := by
  rw [pinned, pinned, show m+n-1 = m-1+n by omega, Ha, ← add_assoc]
  congr 2
  omega

theorem ep_com (i : ℤ) {a : ℤ} {n : ℕ} (h : i < a) (g : a+n < i+N) :
    Commute (C.p.e i) (C.q.V a n) :=
  (C.q.Vcom fun j _ _ => (C.distant (by omega) (by omega)).symm).symm

theorem eh_com (i : ℤ) {a : ℤ} {n : ℕ} (h : i ≤ a) (g : a+n+1 < i+N) :
    Commute (C.p.e i) (C.H a n) := by
  unfold H
  apply Commute.sum_right
  intro j hj
  have := Finset.mem_range.mp hj
  exact (negR (C.p.com ..)).mul_right (negR (C.distant (by omega) (by omega)))

theorem en_com {a : ℤ} {n : ℕ} (h : 1 ≤ n) (g : n+1 < N) :
    Commute (C.p.e a) (C.pinned (a+1) n) :=
  (negR (C.distant (by omega) (by omega))).add_right (C.eh_com a (by omega) (by omega))

variable [PartialOrder A] [StarOrderedRing A]

theorem h0_pos (hN : 2 < N) (a : ℤ) : 0 ≤ C.h0 a :=
  ((C.p.proj _).one_sub.mul (C.q.proj _).one_sub
    (negLR (C.distant (by omega) (by omega)))).nonneg

theorem H_pos (hN : 2 < N) (a : ℤ) (n : ℕ) : 0 ≤ C.H a n :=
  Finset.sum_nonneg fun _ _ => C.h0_pos hN _

theorem H_le (hN : 2 < N) (a : ℤ) {m n : ℕ} (hm : m ≤ n) : C.H a m ≤ C.H a n := by
  calc
    _ ≤ C.H a m + C.H (a+m) (n-m) := le_add_of_nonneg_right (C.H_pos hN ..)
    _ = _ := by rw [← Ha, Nat.add_sub_of_le hm]

theorem en_le (a : ℤ) {n : ℕ} (h : 1 ≤ n) (g : n+1 < N) :
    (1-C.p.e a)*C.pinned (a+1) n ≤ C.H a n := by
  rw [pinned, mul_add, ← h0]
  have e : C.H a n = C.h0 a + C.H (a+1) (n-1) := by
    rw [← Hf, Nat.sub_add_cancel h]
  rw [e]
  exact add_le_add le_rfl (ord_self (C.p.proj a).one_sub
    (negL (C.eh_com a (by omega) (by omega))) (C.H_pos (by omega) _ _))

def PinnedBound (M : ℕ) (u : ℝ) : Prop :=
  ∀ (a : ℤ) {n : ℕ}, 1 ≤ n → n ≤ M → u • (1-C.q.V a n) ≤ C.pinned a n

/-- Split at the first vacant-test failure.  The branches are orthogonal so
the cost of this comparison is independent of the number of possible cuts. -/
theorem zone (a : ℤ) {k n M : ℕ} {u : ℝ} (h : k+n ≤ M+1) (hn : 1 ≤ n)
    (hN : k+n < N) (hu : 0 ≤ u) (B : C.PinnedBound M u) :
    u • ((1-C.p.V a k)*(1-C.q.V (a+k) n)) ≤ C.H a (k+n-1) := by
  induction k generalizing a with
  | zero =>
    rw [Cells.V0, sub_self, zero_mul, smul_zero]
    unfold H
    apply Finset.sum_nonneg
    intro j hj
    have := Finset.mem_range.mp hj
    exact C.h0_pos (by omega) _
  | succ k ih =>
    let z := C.p.e a
    let e := C.p.V (a+1) k
    let f := (1-C.q.V (a+1+k) n)
    let y := C.H a (k+n)
    have he : Commute z e := (C.p.comV ..).symm
    have hf : Commute z f := negR (C.ep_com _ (by omega) (by omega))
    have hy : Commute z y := C.eh_com _ (by omega) (by omega)
    have q : u • f ≤ C.pinned (a+1) (k+n) :=
      (smul_le_smul_of_nonneg_left (sub_le_sub_left (C.q.v_le (by omega) (by omega)) _) hu).trans
        (B _ (by omega) (by omega))
    have b := mul_ord (C.p.proj a).one_sub ((negL hf).smul_right u)
      (negL (C.en_com (by omega) (by omega))) q
    rw [mul_smul_comm] at b
    have d : u • ((1-z)*f) ≤ y := b.trans (C.en_le _ (by omega) (by omega))
    have left := mul_ord (C.p.proj a).one_sub
      ((((Commute.refl (1-z)).mul_right (negL hf))).smul_right u) (negL hy) d
    have hz : IsStarProjection z := C.p.proj _
    change (1-z) * _ ≤ (1-z) * y at left
    rw [mul_smul_comm, ← mul_assoc, pm hz.one_sub] at left
    have c : C.H (a+1) (k+n-1) ≤ y := by
      unfold y
      rw [show k+n = (k+n-1)+1 by omega, C.Hf]
      exact le_add_of_nonneg_left (C.h0_pos (by omega) _)
    have right := mul_ord hz (((negR he).mul_right hf).smul_right u) hy
      ((ih (a+1) (by omega) (by omega)).trans c)
    rw [mul_smul_comm] at right
    rw [Cells.VF, show a+↑(k+1) = a+1+k by omega, show k+1+n-1=k+n by omega]
    change u • ((1-z*e)*f) ≤ y
    rw [show (1-z*e)*f=(1-z)*f+z*((1-e)*f) by noncomm_ring, smul_add]
    exact (add_le_add left right).trans_eq (by noncomm_ring)

end Pair

end
end Theory.KitaevStrict
