import math.KitaevRelativeBound

/-!
# The two vacua and the periodic Hamiltonian

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Vacua`, `Tests`, `Translation`, `Square`, `Normalization`, `LongArc`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Rank and irreducibility from a commuting family of two-level tests -/

section Rank

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem single_from_trace {p : Mat ι} (hp : IsIdempotentElem p) (ht : p.trace = 1)
    (x : Mat ι) : ∃ c : ℂ, p*x*p=c • p := by
  let f := Matrix.toLinAlgEquiv' p
  have hf : IsIdempotentElem f := hp.map Matrix.toLinAlgEquiv'
  have ht' : LinearMap.trace ℂ _ f = 1 := (Matrix.trace_toLin'_eq p).trans ht
  have h : Module.finrank ℂ (LinearMap.range f) = 1 := by
    rw [((LinearMap.isProj_range_iff_isIdempotentElem f).mpr hf).trace] at ht'
    exact_mod_cast ht'
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show
    0 < Module.finrank ℂ (LinearMap.range f) by omega)
  have all := (finrank_eq_one_iff_of_nonzero' v hv).mp h
  let g := Matrix.toLinAlgEquiv' x
  obtain ⟨c,hc⟩ := all (f.rangeRestrict (g v))
  refine ⟨c, Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [map_mul, map_mul, map_smul]
  apply LinearMap.ext
  intro w
  obtain ⟨d,hd⟩ := all (f.rangeRestrict w)
  have ed : d • (v : ι → ℂ) = f w := congrArg Subtype.val hd
  have ec : c • (v : ι → ℂ) = f (g v) := congrArg Subtype.val hc
  change f (g (f w)) = c • f w
  rw [← ed, map_smul, map_smul, ← ec, smul_comm]

end Rank

section Stack
variable {A : Type*} [CStarAlgebra A]

def stack (e : ℤ → A) : ℕ → A
  | 0 => 1
  | k+1 => stack e k * e k

theorem stackC {e : ℤ → A} {a : A} {n : ℕ} (h : ∀ j : ℕ, j < n → Commute a (e j)) :
    Commute a (stack e n) := by
  induction n with
  | zero => exact .one_right _
  | succ n ih => exact (ih (fun j hj => h j (by omega))).mul_right (h n (by omega))

theorem stackP {e : ℤ → A} (p : ∀ i : ℤ, IsStarProjection (e i))
    (c : ∀ i j, Commute (e i) (e j)) (n : ℕ) : IsStarProjection (stack e n) := by
  induction n with
  | zero => exact .one _
  | succ n ih => exact ih.mul (p _) (stackC (fun j _ => c ..)).symm

theorem vac_eq_stack {N : ℕ} {T : Shift N A} (C : Cells T) :
    C.vac = stack C.e N := by
  suffices ∀ n, C.V 0 n = stack C.e n from this N
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Cells.VS, stack, ih, zero_add]

end Stack

/- All N independent tests have a common one-dimensional range. -/
variable {N : ℕ}

structure Tests (N : ℕ) (e u : ℤ → Register N) : Prop where
  p : ∀ i, IsStarProjection (e i)
  com : ∀ i j, Commute (e i) (e j)
  sa : ∀ i, star (u i) = u i
  sq : ∀ i, u i * u i = 1
  flip : ∀ i, u i * e i * u i = 1 - e i
  other : ∀ i j, ¬Int.ModEq N i j → Commute (u i) (e j)

namespace Tests
variable {e u : ℤ → Register N} (F : Tests N e u)
include F

theorem commute_previous {k : ℕ} (h : k < N) : Commute (u k) (stack e k) :=
  stackC fun j hj => F.other _ _ (fun he => mod_ne (by omega) (by omega) he.symm)

theorem tr_step {k : ℕ} (h : k < N) :
    (stack e (k+1)).trace + (stack e (k+1)).trace = (stack e k).trace := by
  have r : u k * stack e (k+1) * u k = stack e k - stack e (k+1) := by
    rw [stack, ← mul_assoc, (F.commute_previous h).eq, mul_assoc, mul_assoc,
      ← mul_assoc (u k) (e k), F.flip, mul_sub, mul_one]
  have t := congrArg Matrix.trace r
  rw [trace_mul_cycle, F.sq, one_mul, trace_sub] at t
  exact eq_sub_iff_add_eq.mp t

theorem tr_vac : (stack e N).trace = 1 := by
  have g (n : ℕ) (hn : n ≤ N) : 2^n * (stack e n).trace = 2^N := by
    induction n with
    | zero => simp [stack, Matrix.trace_one, Bits]
    | succ n ih =>
      rw [pow_succ, mul_assoc, two_mul, F.tr_step hn, ih (by omega)]
  exact mul_left_cancel₀ (show (2:ℂ)^N ≠ 0 by positivity) (by rw [mul_one, g N le_rfl])

theorem stack_single (x : Register N) : ∃ z : ℂ, stack e N * x * stack e N = z • stack e N :=
  single_from_trace (stackP F.p F.com N).isIdempotentElem F.tr_vac x

theorem asFrame {T : Shift N (Register N)} {C : Cells T} (h : C.e = e) : Frame C u := by
  refine ⟨F.sa,F.sq,by rw [h]; exact F.flip,by rw [h]; exact F.other,?_⟩
  rw [vac_eq_stack, h]
  exact F.stack_single

theorem norm_vacuum {x : Register N} (he : ∀ i, Commute (e i) x)
    (hu : ∀ i, Commute (u i) x) :
    ‖x‖ ≤ ‖x * stack e N‖ := by
  have a (k : ℕ) (hk : k ≤ N) : ‖x‖ ≤ ‖x * stack e k‖ := by
    induction k with
    | zero => rw [stack,mul_one]
    | succ k ih =>
      rw [stack, ← mul_assoc]
      exact (ih (by omega)).trans (flip_norm (F.p _) (F.sa _) (F.flip _)
        ((he k).mul_right (stackC (fun j _ => F.com ..)))
        ((hu k).mul_right (F.commute_previous hk)))
  exact a N le_rfl

theorem scalar {x : Register N} (he : ∀ i, Commute (e i) x) (hu : ∀ i, Commute (u i) x) :
    ∃ z : ℂ, x = z • (1 : Register N) := by
  obtain ⟨z,hz⟩ := F.stack_single x
  have h : Commute x (stack e N) := stackC fun j _ => (he j).symm
  rw [← h.eq, mul_assoc, pm (stackP F.p F.com _)] at hz
  have k := F.norm_vacuum (x := x-z • (1 : Register N))
    (fun i => (he i).sub_right ((Commute.one_right _).smul_right z))
    (fun i => (hu i).sub_right ((Commute.one_right _).smul_right z))
  rw [sub_mul,smul_mul_assoc,one_mul,hz,sub_self,norm_zero] at k
  exact ⟨z,sub_eq_zero.mp (norm_le_zero_iff.mp k)⟩

end Tests

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Vacuum generators in the original Jordan–Wigner register -/

section Sign
variable {A : Type*} [CStarAlgebra A] {x y : A}

def plusP (x : A) := (1/2:ℝ) • ((1:A) + x)

theorem plus_proj (hs : star x = x) (ht : x*x = 1) : IsStarProjection (plusP x) := by
  have a : IsSelfAdjoint x := hs
  refine ⟨?_, IsSelfAdjoint.smul (.all (1/2:ℝ)) ((show IsSelfAdjoint (1:A) from star_one _).add a)⟩
  change plusP x * plusP x = plusP x
  rw [plusP,smul_mul_smul_comm,add_mul,mul_add x,ht,one_mul,mul_one]
  module

theorem plus_comm (h : Commute x y) : Commute (plusP x) (plusP y) :=
  (((Commute.one_left _).add_left ((Commute.one_right _).add_right h)).smul_left _).smul_right _

theorem plus_fix (h : x*x=1) : x * plusP x = plusP x := by
  rw [plusP,mul_smul_comm,mul_add,mul_one,h,add_comm]

theorem plus_anti (h : x*y=-(y*x)) (g : x*x=1) : x * plusP y * x = 1-plusP y := by
  rw [plusP,mul_smul_comm,mul_add,mul_one,h,smul_mul_assoc,add_mul,
    neg_mul,mul_assoc,g,mul_one]
  module

theorem plus_half (h : x*y=-(y*x)) (g : x*x=1) :
    plusP x * plusP y * plusP x = (1/2:ℝ) • plusP x := by
  have w : (1+x)*(1+y)*(1+x) = (((1:A) + x) + (1+x)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, g, h,
      neg_mul, mul_assoc y x x]
    abel
  rw [plusP,plusP,smul_mul_smul_comm,smul_mul_smul_comm,w]
  module

end Sign

open scoped Fin.CommRing

namespace JW
variable {N : ℕ} [NeZero N]

def B (N : ℕ) [NeZero N] (j : ℤ) : Register N := b (j : Fin N)
def C (N : ℕ) [NeZero N] (j : ℤ) : Register N := c (j : Fin N)
def test (N : ℕ) [NeZero N] (d : ℤ) (z : ℂ) (i : ℤ) := z • (B N (i+d) * C N i)

def Z (N : ℕ) [NeZero N] := test N 0 Complex.I
def X (N : ℕ) [NeZero N] := test N 1 (-Complex.I)

theorem Bperiod {i j : ℤ} (h : Int.ModEq N i j) : B N i = B N j := by
  rw [B,B,(CharP.intCast_eq_intCast (Fin N) N).mpr h]

theorem Cperiod {i j : ℤ} (h : Int.ModEq N i j) : C N i = C N j := by
  rw [C,C,(CharP.intCast_eq_intCast (Fin N) N).mpr h]

@[simp] theorem Bs (i : ℤ) : star (B N i) = B N i := b_herm _
@[simp] theorem Cs (i : ℤ) : star (C N i) = C N i := c_herm _
@[simp] theorem Bsq (i : ℤ) : B N i * B N i = 1 := b_sq _
@[simp] theorem Csq (i : ℤ) : C N i * C N i = 1 := c_sq _

theorem BB {i j : ℤ} (h : ¬ Int.ModEq N i j) :
    B N i * B N j = -(B N j * B N i) :=
  b_anti (fun e => h ((CharP.intCast_eq_intCast (Fin N) N).mp e))

theorem CC {i j : ℤ} (h : ¬ Int.ModEq N i j) :
    C N i * C N j = -(C N j * C N i) :=
  c_anti (fun e => h ((CharP.intCast_eq_intCast (Fin N) N).mp e))

theorem BC (i j : ℤ) : B N i * C N j = -(C N j * B N i) := bc_anti _ _
theorem CB (i j : ℤ) : C N i * B N j = -(B N j * C N i) := cb_anti _ _

theorem test_sq {z : ℂ} (h : z * z = -1) (d i : ℤ) :
    test N d z i * test N d z i = 1 := by
  rw [test,smul_mul_smul_comm,h,neg_smul,one_smul,← mul_assoc,mul_assoc _ (C N i),
    CB, mul_neg, neg_mul, neg_neg, ← mul_assoc, Bsq, one_mul,Csq]

theorem test_sa {z : ℂ} (h : star z = -z) (d i : ℤ) : star (test N d z i) = test N d z i := by
  rw [test,star_smul,star_mul,h,Bs,Cs,CB,neg_smul,smul_neg,neg_neg]

theorem tt_far {i j d f : ℤ} (h₁ : ¬Int.ModEq N (i+d) (j+f))
    (h₂ : ¬Int.ModEq N i j) (z w : ℂ) : Commute (test N d z i) (test N f w j) :=
  ((show Commute (B N (i+d)*C N i) (B N (j+f)*C N j) from
    comm_pairs (BB h₁) (BC ..) (CB ..) (CC h₂)).smul_left z).smul_right w

theorem tt_comm (d : ℤ) (z : ℂ) (i j : ℤ) : Commute (test N d z i) (test N d z j) := by
  by_cases h : Int.ModEq N i j
  · rw [test,test,Bperiod (h.add_right d),Cperiod h]
  · exact tt_far (fun e => h (Int.ModEq.add_right_cancel (Int.ModEq.refl d) e)) h z z

theorem C_test {i j : ℤ} (h : ¬Int.ModEq N i j) (d : ℤ) (z : ℂ) :
    Commute (C N i) (test N d z j) :=
  (show Commute (C N i) (B N (j+d) * C N j) from comm_two (CB ..) (CC h)).smul_right z

theorem B_test {i j d : ℤ} (h : ¬Int.ModEq N i (j+d)) (z : ℂ) :
    Commute (B N i) (test N d z j) :=
  (show Commute (B N i) (B N (j+d) * C N j) from comm_two (BB h) (BC ..)).smul_right z

theorem C_anti (d i : ℤ) (z : ℂ) :
    C N i * test N d z i = -(test N d z i * C N i) := by
  rw [test,mul_smul_comm,← mul_assoc, CB,neg_mul,mul_assoc, smul_neg, smul_mul_assoc,mul_assoc]

theorem B_anti (d i : ℤ) (z : ℂ) :
    B N (i+d) * test N d z i = -(test N d z i * B N (i+d)) := by
  rw [test,mul_smul_comm, smul_mul_assoc, mul_assoc _ (C N i),CB,mul_neg,smul_neg,neg_neg]

theorem tests (d : ℤ) (z : ℂ) (hz : star z = -z) (h : z * z = -1) :
    Tests N (fun i => plusP (test N d z i)) (C N) where
  p i := plus_proj (test_sa hz d i) (test_sq h d i)
  com i j := plus_comm (tt_comm d z i j)
  sa := Cs
  sq := Csq
  flip i := plus_anti (C_anti d i z) (Csq i)
  other _ _ h := ((Commute.one_right _).add_right (C_test h d z)).smul_right _

theorem Ztests : Tests N (fun i => plusP (Z N i)) (C N) :=
  tests 0 Complex.I (by simp) Complex.I_mul_I

theorem Xtests : Tests N (fun i => plusP (X N i)) (C N) :=
  tests 1 (-Complex.I) (by simp) (by simp)

@[simp] theorem Zsq (i : ℤ) : Z N i * Z N i = 1 := test_sq Complex.I_mul_I _ _
@[simp] theorem Xsq (i : ℤ) : X N i * X N i = 1 := test_sq (by simp) _ _
@[simp] theorem Zs (i : ℤ) : star (Z N i) = Z N i := test_sa (by simp) _ _
@[simp] theorem Xs (i : ℤ) : star (X N i) = X N i := test_sa (by simp) _ _

theorem ZX_far {i j : ℤ} (h : ¬Int.ModEq N i j) (k : ¬Int.ModEq N i (j+1)) :
    Commute (Z N i) (X N j) := tt_far (by simpa) h _ _

theorem ZX_right {j : ℤ} (h : 1 < N) :
    Z N (j+1) * X N j = -(X N j * Z N (j+1)) := by
  have a := C_test (N := N) (i := j+1) (j := j)
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) 1 (-Complex.I)
  rw [Z, test, add_zero, X, smul_mul_assoc, mul_assoc, a.eq, ← mul_assoc, B_anti,
    neg_mul,smul_neg,mul_smul_comm, mul_assoc]

theorem XZ_same {j : ℤ} (h : 1 < N) :
    X N j * Z N j = -(Z N j * X N j) := by
  have a := B_test (N := N) (i := j+1) (j := j) (d := 0)
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) Complex.I
  rw [X,test,Z,smul_mul_assoc,mul_assoc,C_anti,mul_neg,← mul_assoc,a.eq,
    smul_neg,mul_smul_comm,mul_assoc]

theorem bridge (j : ℤ) : Z N j * B N (j+1) = B N j * X N j := by
  rw [Z, X, test, test, add_zero, smul_mul_assoc,mul_smul_comm,mul_assoc,
    CB, mul_neg,smul_neg,neg_smul]

theorem bridge_stack (n : ℕ) : stack (Z N) n * B N n = B N 0 * stack (X N) n := by
  induction n with
  | zero => simp [stack]
  | succ n ih => rw [stack,Nat.cast_succ,mul_assoc,bridge,← mul_assoc,ih,stack,mul_assoc]

theorem parity_zero {n : ℕ} (h : 0 < n) (k : n ≤ N) :
    B N 0 * stack (Z N) n = -(stack (Z N) n * B N 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases v : n=0
    · simpa [v,stack,Z] using (B_anti (N := N) 0 0 Complex.I)
    have a : Commute (B N 0) (Z N n) := B_test (mod_ne (by omega) (by omega)) _
    rw [stack, ← mul_assoc, ih (by omega) (by omega), neg_mul,mul_assoc, a.eq, mul_assoc]

theorem parity_twist : stack (Z N) N = -stack (X N) N := by
  have v := bridge_stack (N := N) N
  rw [Bperiod (N := N) (i := N) (j := 0) (by simp [Int.ModEq])] at v
  have u := congrArg (B N 0 * ·) (parity_zero (NeZero.pos N) le_rfl)
  rwa [v,mul_neg,← mul_assoc, Bsq,one_mul, ← mul_assoc, Bsq,one_mul] at u

theorem fixed_vac {T : Shift N (Register N)} (p : Cells T) {y : ℤ → Register N}
    (hp : ∀ i, p.e i = plusP (y i)) (hy : ∀ i, y i * y i = 1) :
    stack y N * p.vac = p.vac ∧ p.vac * stack y N = p.vac := by
  have h (i : ℤ) : p.e i * p.vac = p.vac ∧ p.vac * p.e i = p.vac :=
    ⟨(p.comV 0 N i).eq.symm.trans (p.absorb_mod inside_full),p.absorb_mod inside_full⟩
  have u (i : ℤ) : y i * p.vac = p.vac := by
    calc
      _ = y i * p.e i * p.vac := by rw [mul_assoc,(h i).1]
      _ = _ := by rw [show y i * p.e i = p.e i by rw [hp,plus_fix (hy _)],(h i).1]
  have w (i : ℤ) : p.vac * y i = p.vac := by
    calc
      _ = p.vac * (p.e i * y i) := by rw [← mul_assoc,(h i).2]
      _ = _ := by
        rw [show p.e i * y i = p.e i by rw [hp,plusP,smul_mul_assoc,add_mul,one_mul,hy,add_comm],
          (h i).2]
  suffices ∀ n, stack y n * p.vac = p.vac ∧ p.vac * stack y n = p.vac from this N
  intro n
  induction n with
  | zero => simp [stack]
  | succ n ih => rw [stack, mul_assoc, u, ih.1, ← mul_assoc, ih.2,w]; exact ⟨rfl,rfl⟩

theorem twist {T : Shift N (Register N)} (p q : Cells T)
    (hp : ∀ i, p.e i = plusP (Z N i)) (hq : ∀ i, q.e i = plusP (X N i)) :
    p.vac * q.vac = 0 := by
  have v := congrArg (· * q.vac) (fixed_vac p hp Zsq).2
  rw [parity_twist,mul_neg,neg_mul, mul_assoc,(fixed_vac q hq Xsq).1] at v
  have a : (2:ℝ) • (p.vac*q.vac) = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp v
  exact (smul_eq_zero.mp a).resolve_left (by norm_num)

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Exact periodic translations by simultaneous permutation of both species -/

namespace JW

section Reflection
variable {A I : Type*} [CStarAlgebra A] [DecidableEq I]

theorem diff_square (g : I → A) (hs : ∀ i, g i * g i = 1)
    (ha : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i)) {i j : I} (h : i ≠ j) :
    (g i-g j)*(g i-g j) = 1+1 := by
  rw [sub_mul, mul_sub,mul_sub,hs,hs,ha h]
  abel

theorem reflect (g : I → A) (hs : ∀ i, g i * g i = 1)
    (ha : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i)) {i j : I} (k : I) :
    (g i-g j)*g k = -(g (Equiv.swap i j k)*(g i-g j)) := by
  by_cases hi : k = i
  · rw [hi, Equiv.swap_apply_left,sub_mul,mul_sub,hs,hs]; abel
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right,sub_mul,mul_sub,hs,hs]; abel
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,sub_mul, mul_sub,ha hi,ha hj]
  abel

theorem double_unitary {x y : A} (hx : star x = x) (hy : star y = y)
    (sx : x*x = 1+1) (sy : y*y = 1+1) :
    (1/2:ℝ) • (x*y) ∈ unitary A := by
  have l (a b : A) (ha : a*a=1+1) (hb : b*b=1+1) :
      (1/2:ℝ) • (a*b) * ((1/2:ℝ) • (b*a)) = 1 := by
    rw [smul_mul_smul_comm, ← mul_assoc, mul_assoc a b b, hb, mul_add,mul_one,
      add_mul, ha]
    module
  rw [Unitary.mem_iff, star_smul, star_trivial,star_mul,hx,hy]
  exact ⟨l y x sy sx,l x y sx sy⟩

end Reflection

variable {N : ℕ}

def Implements (u : unitary (Register N)) (σ : Equiv.Perm (Fin N)) :=
  (∀ k, (u : Register N)*b k = b (σ k)*u.val) ∧
  (∀ k, (u : Register N)*c k = c (σ k)*u.val)

theorem permute (σ : Equiv.Perm (Fin N)) : ∃ u, Implements u σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    refine ⟨1,?_⟩
    simp [Implements]
  | swap_mul σ i j hij ih =>
    obtain ⟨u,hu,hv⟩ := ih
    let x := b i - b j
    let y := c i - c j
    have a : star x = x := by rw [show x=b i-b j from rfl,star_sub]; exact congrArg₂ (· - ·) (b_herm i) (b_herm j)
    have d : star y = y := by rw [show y=c i-c j from rfl,star_sub]; exact congrArg₂ (· - ·) (c_herm i) (c_herm j)
    have e : (1/2:ℝ) • (x*y) ∈ unitary (Register N) := double_unitary a d
      (diff_square b b_sq b_anti hij) (diff_square c c_sq c_anti hij)
    let w : unitary (Register N) := ⟨_, e⟩
    have wb (k : Fin N) : w.val * b k = b (Equiv.swap i j k) * w.val := by
      have t : y * b k = -(b k * y) := by
        dsimp only [y]; rw [sub_mul,mul_sub,cb_anti,cb_anti]; abel
      have r : x * b k = -(b (Equiv.swap i j k) * x) := reflect b b_sq b_anti k
      change (1/2:ℝ) • (x*y) * _ = _ * ((1/2:ℝ) • (x*y))
      rw [smul_mul_assoc,mul_assoc,t,mul_neg, ← mul_assoc,r,neg_mul,neg_neg,mul_smul_comm,mul_assoc]
    have wc (k : Fin N) : w.val * c k = c (Equiv.swap i j k) * w.val := by
      have t (l : Fin N) : x * c l = -(c l * x) := by
        dsimp only [x]; rw [sub_mul,mul_sub,bc_anti,bc_anti]; abel
      have r : y * c k = -(c (Equiv.swap i j k) * y) := reflect c c_sq c_anti k
      change (1/2:ℝ) • (x*y) * _ = _ * ((1/2:ℝ) • (x*y))
      rw [smul_mul_assoc,mul_assoc,r,mul_neg, ← mul_assoc,t,neg_mul,neg_neg,mul_smul_comm,mul_assoc]
    refine ⟨w*u, fun k => ?_, fun k => ?_⟩
    · change w.val*u.val*b k = b (Equiv.swap i j (σ k)) * (w.val*u.val)
      rw [mul_assoc,hu, ← mul_assoc,wb,mul_assoc]
    · change w.val*u.val*c k = c (Equiv.swap i j (σ k)) * (w.val*u.val)
      rw [mul_assoc,hv, ← mul_assoc,wc,mul_assoc]

open scoped Fin.CommRing
variable [NeZero N]

def rotate (N : ℕ) [NeZero N] (i : ℤ) : unitary (Register N) :=
  (permute (Equiv.addLeft (i : Fin N))).choose

theorem rB (i j : ℤ) :
    (rotate N i).val * B N j = B N (i+j) * (rotate N i).val := by
  rw [B,B,Int.cast_add]
  exact (permute (Equiv.addLeft (i : Fin N))).choose_spec.1 _

theorem rC (i j : ℤ) :
    (rotate N i).val * C N j = C N (i+j) * (rotate N i).val := by
  rw [C,C,Int.cast_add]
  exact (permute (Equiv.addLeft (i : Fin N))).choose_spec.2 _

theorem across {u v : unitary (Register N)} {x y : Register N}
    (hu : u.val * x = y * u.val) (hv : v.val * x = y * v.val) :
    Commute x (star v.val * u.val) := by
  have e : v.val * star v.val = 1 := Unitary.coe_mul_star_self v
  have f : star v.val * v.val = 1 := Unitary.coe_star_mul_self v
  have a : x * star v.val = star v.val * y := by
    calc
      _ = star v.val * (v.val * x) * star v.val := by rw [← mul_assoc,f,one_mul]
      _ = _ := by rw [hv,mul_assoc,mul_assoc,e,mul_one]
  show x * _ = _ * x
  rw [← mul_assoc,a,mul_assoc,mul_assoc,hu]

theorem unique {u v : unitary (Register N)}
    (hb : ∀ i, Commute (B N i) (star v.val * u.val))
    (hc : ∀ i, Commute (C N i) (star v.val * u.val)) :
    Unitary.conjStarAlgAut ℂ _ u = Unitary.conjStarAlgAut ℂ _ v := by
  obtain ⟨z,hz⟩ := Ztests.scalar
    (fun i => ((Commute.one_left _).add_left
      (((hb (i+0)).mul_left (hc i)).smul_left Complex.I)).smul_left _) hc
  refine (Unitary.conjStarAlgAut_ext_iff _ _).mpr ⟨z,?_⟩
  have e : v.val * star v.val = 1 := Unitary.coe_mul_star_self v
  simpa only [← mul_assoc, e,one_mul,mul_smul_comm,mul_one] using congrArg (v.val * ·) hz

def shift (N : ℕ) [NeZero N] : Shift N (Register N) where
  t i := Unitary.conjStarAlgAut ℂ _ (rotate N i)
  zero x := by
    have e : Unitary.conjStarAlgAut ℂ _ (rotate N 0) = Unitary.conjStarAlgAut ℂ _ 1 := by
      apply unique
      · exact fun j => across (rB 0 j) (by simp)
      · exact fun j => across (rC 0 j) (by simp)
    rw [e,map_one]
    rfl
  add a b x := by
    have e : Unitary.conjStarAlgAut ℂ _ (rotate N a * rotate N b) =
        Unitary.conjStarAlgAut ℂ _ (rotate N (a+b)) := by
      apply unique
      · intro i
        apply across (y := B N (a+b+i)) _ (rB _ _)
        change (rotate N a).val*(rotate N b).val*B N i =
          B N (a+b+i) * ((rotate N a).val*(rotate N b).val)
        rw [mul_assoc,rB,← mul_assoc,rB,add_assoc,mul_assoc]
      · intro i
        apply across (y := C N (a+b+i)) _ (rC _ _)
        change (rotate N a).val*(rotate N b).val*C N i =
          C N (a+b+i) * ((rotate N a).val*(rotate N b).val)
        rw [mul_assoc,rC,← mul_assoc,rC,add_assoc,mul_assoc]
    rw [← e,map_mul]
    rfl
  period := by
    intro a b h x
    have e : (a : Fin N) = b := (CharP.intCast_eq_intCast (Fin N) N).mpr h
    have w : rotate N a = rotate N b := congrArg
      (fun y : Fin N => (permute (Equiv.addLeft y)).choose) e
    rw [w]

@[simp] theorem tB (i j : ℤ) : (shift N).t i (B N j) = B N (i+j) := by
  change Unitary.conjStarAlgAut ℂ _ (rotate N i) (B N j) = _
  rw [Unitary.conjStarAlgAut_apply, rB, mul_assoc, show (rotate N i).val *
    star (rotate N i).val = 1 from Unitary.coe_mul_star_self _, mul_one]

@[simp] theorem tC (i j : ℤ) : (shift N).t i (C N j) = C N (i+j) := by
  change Unitary.conjStarAlgAut ℂ _ (rotate N i) (C N j) = _
  rw [Unitary.conjStarAlgAut_apply, rC, mul_assoc, show (rotate N i).val *
    star (rotate N i).val = 1 from Unitary.coe_mul_star_self _, mul_one]

@[simp] theorem tZ (i j : ℤ) : (shift N).t i (Z N j) = Z N (i+j) := by
  simp [Z,test]

@[simp] theorem tX (i j : ℤ) : (shift N).t i (X N j) = X N (i+j) := by
  simp [X,test, add_assoc]

def p (N : ℕ) [NeZero N] : Cells (shift N) where
  e i := plusP (Z N i)
  proj := Ztests.p
  com := Ztests.com
  shift _ _ := by simp [plusP]

def q (N : ℕ) [NeZero N] : Cells (shift N) where
  e i := plusP (X N i)
  proj := Xtests.p
  com := Xtests.com
  shift _ _ := by simp [plusP]

theorem toggle_plus {x y : Register N} (h : x*y=-(y*x)) (g : x*x=1) :
    ((2:ℝ) • plusP x-1)*plusP y = (1-plusP y)*((2:ℝ) • plusP x-1) := by
  have e : (2:ℝ) • plusP x-1=x := by rw [plusP];module
  rw [e,← plus_anti h g,mul_assoc,g,mul_one]

def system (h : 1 < N) : System (shift N) where
  p := p N
  q := q N
  far _ _ a b := plus_comm (ZX_far a b)
  half _ := plus_half (ZX_right h) (Zsq _)
  half' _ := plus_half (XZ_same h) (Xsq _)
  flip₀ j := toggle_plus (by rw [XZ_same h,neg_neg]) (Zsq j)
  flip₁ j := toggle_plus (ZX_right h) (Zsq (j+1))
  twist := twist _ _ (fun _ => rfl) (fun _ => rfl)
  u := C N
  us := tC
  fz := Ztests.asFrame rfl
  fx := Xtests.asFrame rfl

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### The square of a sum of nearest-neighbor odd terms -/

namespace Shift
variable {A : Type*} [CStarAlgebra A] {N : ℕ} (T : Shift N A)

theorem S_mul (x y : A) (h : ∀ i, T.t i y = y) : T.S (x*y) = T.S x * y := by
  simp [S, Finset.sum_mul,h]

theorem mul_S (x y : A) (h : ∀ i, T.t i x = x) : T.S (x*y) = x * T.S y := by
  simp [S, Finset.mul_sum,h]

theorem S_star (x : A) : star (T.S x) = T.S (star x) := by simp [S,star_sum,map_star]

theorem S_sq (hN : 2 < N) (x : A)
    (far : ∀ j : ℕ, 1 < j → j+1 < N → x*T.t j x + T.t j x*x = 0) :
    T.S x * T.S x = T.S (x*x+(x*T.t 1 x + T.t 1 x*x)) := by
  let f (i : ℤ) := x*T.t i x + T.t i x*x
  have t : ∑ j ∈ Finset.range N, f j = ∑ j ∈ ({0,1,N-1} : Finset ℕ), f j := by
    symm
    refine Finset.sum_subset (by
      intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rw [Finset.mem_range]; omega) ?_
    intro j hj h
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact far j (by omega) (by omega)
  have eq : T.t 1 (f (N-1 : ℕ)) = f 1 := by
    unfold f
    rw [map_add,map_mul,map_mul,T.add, show (1:ℤ)+(↑(N-1:ℕ) : ℤ)=N by omega,T.tn,add_comm]
  have z : T.S (f (N-1 : ℕ)) = T.S (f 1) := by rw [← T.S_t 1 (f _),eq]
  rw [Finset.sum_insert (by simp;omega),Finset.sum_insert (by simp;omega),
    Finset.sum_singleton,Nat.cast_zero,Nat.cast_one] at t
  have e : x*T.S x + T.S x*x = f 0+(f 1+f (N-1 : ℕ)) := by
    rw [S, Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact t
  have b := congrArg T.S e
  rw [T.S_add,T.S_mul _ _ (fun i => T.t_S i x), T.mul_S _ _ (fun i => T.t_S i x),
    T.S_add, T.S_add (f 1),z,show f 0 = x*x+x*x by simp [f],T.S_add] at b
  rw [T.S_add]
  apply (smul_right_injective A (show (2:ℝ) ≠ 0 by norm_num))
  dsimp only
  rw [two_smul,b,two_smul]
  unfold f
  abel

end Shift

namespace JW

variable {N : ℕ} [NeZero N]

def a (N : ℕ) [NeZero N] (s : ℝ) (i : ℤ) :=
  1 - (p N).e i + s • (1 : Register N)

def r (N : ℕ) [NeZero N] (s : ℝ) (i : ℤ) := a N s i * B N (i+1)
def R (N : ℕ) [NeZero N] (s : ℝ) := (shift N).S (r N s 0)
def h (N : ℕ) [NeZero N] (s : ℝ) :=
  (1-(p N).e 0)*(1-(q N).e 1) +
    s • ((1-(p N).e 0)+(1-(q N).e 1)-(1/2:ℝ) • (1 : Register N)) +
    (s^2/2) • (1 : Register N)
def H (N : ℕ) [NeZero N] (s : ℝ) := (shift N).S (h N s)

@[simp] theorem ta (s : ℝ) (i j : ℤ) : (shift N).t i (a N s j) = a N s (i+j) := by
  simp [a,Cells.shift]

@[simp] theorem tr (s : ℝ) (i j : ℤ) : (shift N).t i (r N s j) = r N s (i+j) := by
  simp [r,add_assoc]

theorem Ba {i j : ℤ} (h : ¬Int.ModEq N i j) (s : ℝ) : Commute (B N i) (a N s j) := by
  have u : Commute (B N i) (Z N j) := B_test (by simpa) _
  exact (negR (((Commute.one_right _).add_right u).smul_right _)).add_right
    ((Commute.one_right _).smul_right _)

theorem ap (i j : ℤ) (s : ℝ) : Commute (a N s i) (a N s j) :=
  ((negLR ((p N).com i j)).add_left
    ((Commute.one_left _).smul_left _)).add_right ((Commute.one_right _).smul_right _)

theorem aself (i : ℤ) (s : ℝ) : star (a N s i) = a N s i := by
  simp [a, ps ((p N).proj i)]

theorem rself (hN : 1 < N) (i : ℤ) (s : ℝ) : star (r N s i) = r N s i := by
  rw [r,star_mul,Bs,aself,(Ba (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) s).eq]

theorem r_far (s : ℝ) (j : ℕ) (hj : 1 < j) (hk : j+1 < N) :
    r N s 0 * (shift N).t j (r N s 0) + (shift N).t j (r N s 0) * r N s 0 = 0 := by
  have g : Commute (B N 1) (a N s j) := Ba (mod_ne (by omega) (by omega)) _
  have t : Commute (B N (j+1)) (a N s 0) := Ba
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _
  have k : B N 1 * B N (j+1) = -(B N (j+1) * B N 1) := BB (mod_ne (by omega) (by omega))
  rw [tr,add_zero,r,r,zero_add,← mul_assoc,mul_assoc _ (B N 1),g.eq,
    ← mul_assoc (a N s 0), (ap 0 j s).eq, mul_assoc _ (B N 1),k,mul_neg,
    ← mul_assoc _ (a N s 0) (B N 1), mul_assoc _ (B N (j+1)) (a N s 0),
    t.eq,← mul_assoc (a N s j) (a N s 0), mul_assoc _ (B N (j+1)),neg_add_cancel]

theorem r_sq (hN : 1 < N) (s : ℝ) (i : ℤ) :
    r N s i * r N s i =
    (1-(p N).e i) + (2*s) • (1-(p N).e i) + s^2 • (1 : Register N) := by
  have g : Commute (B N (i+1)) (a N s i) := Ba
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _
  rw [r, ← mul_assoc, mul_assoc _ (B N (i+1)),g.eq,mul_assoc,mul_assoc,Bsq,mul_one,a,
    add_mul,mul_add,mul_add,pm ((p N).proj i).one_sub, smul_mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,mul_one,one_mul,mul_one]
  module

theorem a_step (s : ℝ) (i : ℤ) :
    (B N i * a N s i - a N s i * B N i) * B N (i+1) = -X N i := by
  have f : B N i * Z N i = -(Z N i * B N i) := by simpa [Z] using (B_anti (N := N) 0 i Complex.I)
  have v : B N i * a N s i - a N s i * B N i = -(B N i * Z N i) := by
    change B N i * (1-plusP (Z N i)+s • (1:Register N)) -
      (1-plusP (Z N i)+s • (1:Register N)) * B N i = _
    simp only [plusP,add_mul,mul_add,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,f]
    module
  rw [v,Z,test,add_zero,mul_smul_comm, ← mul_assoc,Bsq,one_mul,neg_mul,smul_mul_assoc,
    CB,smul_neg,X,test,neg_smul]

theorem r_next (hN : 2 < N) (s : ℝ) :
    r N s 0 * r N s 1 + r N s 1 * r N s 0 = -(a N s 0 * X N 1) := by
  have t : Commute (B N (1+1)) (a N s 0) := Ba
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _
  have k : B N (1+1) * B N 1 = -(B N 1 * B N (1+1)) :=
    BB (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm)
  have e : r N s 1 * r N s 0 = -(a N s 0 * (a N s 1 * B N 1 * B N (1+1))) := by
    rw [r,r,zero_add,← mul_assoc,mul_assoc _ (B N (1+1)),t.eq,← mul_assoc,
      (ap 1 0 s).eq,mul_assoc _ (B N (1+1)),k,mul_neg,mul_assoc,mul_assoc]
  rw [e,r,r,zero_add,mul_assoc,← mul_assoc (B N 1), ← sub_eq_add_neg, ← mul_sub,← sub_mul,
    a_step,mul_neg]

theorem h_eq (hN : 2 < N) (s : ℝ) :
    (1/2:ℝ) • (r N s 0*r N s 0 + (r N s 0 * r N s 1 + r N s 1 * r N s 0)) = h N s := by
  rw [r_sq (by omega),r_next hN,a,h]
  have g : 1-(q N).e 1 = (1/2:ℝ) • ((1:Register N)-X N 1) := by
    change 1-plusP (X N 1) = _
    rw [plusP]; module
  rw [g,mul_smul_comm,mul_sub,mul_one,add_mul,smul_mul_assoc,one_mul]
  module

theorem square (hN : 2 < N) (s : ℝ) : (1/2:ℝ) • (R N s * R N s) = H N s := by
  rw [R,H,(shift N).S_sq hN _ (r_far s), ← Shift.S_real,tr,add_zero,h_eq hN]

theorem Rself (hN : 2 < N) (s : ℝ) : star (R N s) = R N s := by
  rw [R,Shift.S_star,rself (by omega)]

theorem Hpos (hN : 2 < N) (s : ℝ) : 0 ≤ H N s := by
  rw [← square hN]
  exact smul_nonneg (by norm_num) (by simpa [Rself hN] using star_mul_self_nonneg (R N s))

theorem Hself (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (H N s) :=
  .of_nonneg (Hpos hN s)

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Identification with the catalogue's unmodified ring operator -/

namespace JW
open scoped Fin.CommRing
variable {N : ℕ} [NeZero N]

theorem local_rescale (s α : ℝ) (e : 2*(1+s)*α = 1) :
    (2*α:ℝ) • r N s 0 = (1-(α:ℂ)) • B N 1 +
      (Complex.I * α) • (B N 0 * B N (0+1) * C N 0) := by
  have e' : 2*(1+(s:ℂ))*α=1 := by exact_mod_cast e
  have g : (p N).e 0 = (1/2:ℝ) • (1+Complex.I • (B N 0 * C N 0)) := by
    simp [p,plusP,Z,test]
  rw [r,a,g,zero_add,add_mul,sub_mul,smul_mul_assoc,one_mul,add_mul,one_mul,smul_mul_assoc,
    smul_mul_assoc,one_mul,mul_assoc,CB,mul_neg,← mul_assoc]
  simp only [← Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show (1:ℂ)-α = 2*(1+(s:ℂ))*α-α by rw [e']]
  module

theorem charge_rescale (s α : ℝ) (e : 2*(1+s)*α = 1) :
    charge N α = (2*α:ℝ) • R N s := by
  rw [R, ← Shift.S_real,local_rescale s α e,Shift.S_add]
  have u : (shift N).S ((1-(α:ℂ)) • B N 1) = (shift N).S ((1-(α:ℂ)) • B N 0) := by
    simpa using (shift N).S_t 1 ((1-(α:ℂ)) • B N 0)
  rw [u, ← Shift.S_add,Shift.S, Finset.sum_range,charge]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [map_add,map_smul,map_mul,tB,tC,add_zero]
  simp [B,C]

theorem ham_rescale (hN : 2 < N) (s α : ℝ) (e : 2*(1+s)*α = 1) :
    hamiltonian N α = ((2*α)^2) • H N s := by
  rw [hamiltonian,charge_rescale s α e, pow_two, smul_mul_smul_comm,← square hN,
    show (1/2:ℂ)=((1/2:ℝ) : ℂ) by norm_num,Complex.coe_smul,smul_comm,pow_two]

def P (N : ℕ) [NeZero N] := (q N).vac + (p N).vac

theorem proj (hN : 1 < N) : IsStarProjection (P N) := (system hN).gp

theorem tr_p : (p N).vac.trace = 1 := by
  rw [vac_eq_stack]
  exact Ztests.tr_vac

theorem tr_q : (q N).vac.trace = 1 := by
  rw [vac_eq_stack]
  exact Xtests.tr_vac

theorem pne : (p N).vac ≠ 0 := by
  intro e
  have := tr_p (N := N)
  rw [e,trace_zero] at this
  exact zero_ne_one this

theorem qne : (q N).vac ≠ 0 := by
  intro e
  have := tr_q (N := N)
  rw [e,trace_zero] at this
  exact zero_ne_one this

theorem tpq : (p N).vac * (q N).vac = 0 := twist _ _ (fun _ => rfl) (fun _ => rfl)

theorem tqp : (q N).vac * (p N).vac = 0 := by
  simpa only [star_mul,ps (p N).vP_all,ps (q N).vP_all,star_zero] using
    congrArg star (tpq (N := N))

@[simp] theorem tP (i : ℤ) : (shift N).t i (P N) = P N := by simp [P]

theorem cmp (hN : 2 < N) : Commute (1-(p N).e 0) (1-(q N).e 1) :=
  negLR ((system (show 1 < N by omega)).distant (i := 0) (j := 1) (by omega) (by omega))

theorem h_0 : h N 0 = (1-(p N).e 0)*(1-(q N).e 1) := by simp [h]

theorem H_0 (hN : 1 < N) : H N 0 = (shift N).S ((system hN).h0 0) := by
  rw [H,h_0]
  rfl

theorem annihilate (hN : 2 < N) : H N 0 * P N = 0 := by
  rw [H,← Shift.S_mul _ _ _ tP,h_0,P,mul_add,mul_assoc,sub_mul _ _ (q N).vac,one_mul,
    Cells.a_vac,sub_self,mul_zero, (cmp hN).eq,mul_assoc,sub_mul _ _ (p N).vac,one_mul, Cells.a_vac,sub_self,
    mul_zero,zero_add,Shift.S_zero]

theorem reference (hN : 512 < N) : (1/60:ℝ) • (1-P N) ≤ H N 0 := by
  rw [H_0 (by omega)]
  apply (system (show 1 < N by omega)).ring_gap hN
  rw [← H_0]
  exact annihilate (by omega)

def parityOp (N : ℕ) [NeZero N] := stack (Z N) N

theorem Pi_self : star (parityOp N) = parityOp N := by
  suffices ∀ n, star (stack (Z N) n) = stack (Z N) n from this _
  intro n
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack,star_mul,ih,Zs]
    exact stackC fun _ _ => tt_comm ..

theorem PiP : parityOp N * (p N).vac = (p N).vac ∧ (p N).vac * parityOp N = (p N).vac :=
  fixed_vac (p N) (fun _ => rfl) Zsq

theorem PiQ : parityOp N * (q N).vac = -(q N).vac ∧ (q N).vac * parityOp N = -(q N).vac := by
  rw [parityOp,parity_twist,neg_mul,mul_neg]
  obtain ⟨a,b⟩ := fixed_vac (q N) (fun _ => rfl) Xsq
  rw [a,b]
  exact ⟨rfl,rfl⟩

theorem PiB (j : ℤ) : B N j * parityOp N = -(parityOp N * B N j) := by
  obtain ⟨i,hi,hj,he⟩ := inside_full (N := N) (i := j) (a := 0)
  rw [Bperiod he,parityOp]
  suffices ∀ n : ℕ, i < n → n ≤ N →
      B N i * stack (Z N) n = -(stack (Z N) n * B N i) from this N (by omega) le_rfl
  intro n hn h
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stack, ← mul_assoc]
    by_cases a : i = n
    · subst i
      have w : Commute (B N n) (stack (Z N) n) := stackC fun k hk =>
        B_test (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _
      have v : B N n * Z N n = -(Z N n * B N n) := by
        simpa [Z] using (B_anti (N := N) 0 n Complex.I)
      rw [w.eq,mul_assoc,v,mul_neg,mul_assoc]
    · have w : Commute (B N i) (Z N n) := B_test (mod_ne (by omega) (by omega)) _
      rw [ih (by omega) (by omega),neg_mul,mul_assoc,w.eq,mul_assoc]

theorem PiZ (j : ℤ) : Commute (parityOp N) (Z N j) := (stackC fun _ _ => tt_comm ..).symm

theorem PiR (s : ℝ) : R N s * parityOp N = -(parityOp N * R N s) := by
  rw [R, Shift.S, Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have m : Commute (parityOp N) (a N s j) :=
    (negR (((Commute.one_right _).add_right (PiZ j)).smul_right _)).add_right
      ((Commute.one_right _).smul_right _)
  rw [tr,add_zero,r,mul_assoc,PiB,mul_neg,← mul_assoc,← m.eq,mul_assoc]

theorem PiH (hN : 2 < N) (s : ℝ) : Commute (parityOp N) (H N s) := by
  rw [← square hN]
  apply Commute.smul_right
  show parityOp N * _ = _ * parityOp N
  rw [mul_assoc (R N s), PiR, mul_neg, ← mul_assoc (R N s), PiR,neg_mul,neg_neg,mul_assoc]

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### An almost full arc with a separate boundary test -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

namespace Cells
variable (C : Cells T)


theorem missing_tests [NeZero N] (a : ℤ) (m k : ℕ) (h : N ≤ 3*(m+1)) (hk : m+k=N) :
    T.S (C.V a m) ≤ (N:ℝ) • C.vac + (3*k:ℝ) • (1:A) := by
  have u : T.S (C.V a m) ≤ T.S (C.V a (m+k)) + (3*k:ℝ) • (1:A) := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      have z := C.mark_total a (m+k) (by omega)
      rw [mark,mul_sub,mul_one,← VS,T.S_sub] at z
      apply ih.trans
      apply le_trans (add_le_add (sub_le_iff_le_add.mp z) le_rfl)
      exact le_of_eq (by rw [Nat.cast_succ,Nat.add_succ]; module)
  rw [C.v_full _ hk.ge,T.S_fixed C.svac] at u
  exact u

end Cells

namespace Pair
variable (C : Pair T) [NeZero N]

theorem ordered_cost (a : ℤ) {k n : ℕ} (hn : 1 ≤ n) (hN : k+n < N) :
    (1-C.p.V a k)*(1-C.q.V (a+k) n) ≤ (29:ℝ) • C.H a (k+n-1) := by
  have b : C.PinnedBound (N-1) (1/29) := by
    intro i j hj hj'
    exact (smul_le_smul_of_nonneg_right (by norm_num : (1/29:ℝ) ≤ 23/660)
      (C.q.vP ..).one_sub.nonneg).trans (C.directed_gap i j hj (by omega))
  have z := C.zone a (k:=k) (n:=n) (by omega) hn hN (by norm_num) b
  apply le_of_smul_le_smul_left _ (by norm_num : (0:ℝ)<1/29)
  rwa [smul_smul, show (1/29:ℝ)*29=1 by norm_num,one_smul]

end Pair

section Estimates
variable {t x l u h : A}

theorem conditioned_cost (pt : IsStarProjection t) (px : IsStarProjection x)
    (pl : IsStarProjection l) (tx : Commute t x) (tl : Commute t l) (xl : Commute x l)
    (th : Commute t h) (b : (1-x)*(1-l) ≤ h) : t ≤ x+t*l+t*h := by
  have r := mul_ord pt ((negR tx).mul_right (negR tl)) th b
  have z := ((tx.mul_right tl).mul_nonneg pt.nonneg (xl.mul_nonneg px.nonneg pl.nonneg))
  have e := ord_self pt tx px.nonneg
  rw [mul_sub (1-x),mul_one,sub_mul 1 x,mul_sub t,mul_sub t,mul_sub t,one_mul,mul_one] at r
  apply sub_nonneg.mp
  apply (add_nonneg (sub_nonneg.mpr r) (add_nonneg z (sub_nonneg.mpr e))).trans_eq
  abel

theorem bump (pt : IsStarProjection t) (tl : Commute t l) (tu : Commute t u)
    (b : l ≤ u+(1/1024:ℝ) • (1:A)) : t*l ≤ t*u+(1/1024:ℝ) • (1:A) := by
  have a := mul_ord pt tl (tu.add_right ((Commute.one_right _).smul_right _)) b
  rw [mul_add,mul_smul_comm,mul_one] at a
  exact a.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_left pt.le_one (by norm_num)))

theorem nearly_disjoint (px : IsStarProjection x) (pl : IsStarProjection l)
    (c : ‖x*l‖ ≤ (1/2:ℝ)^11) : x ≤ (1-l)+(1/1024:ℝ) • (1:A) := by
  have r := leR (px.isSelfAdjoint.add pl.isSelfAdjoint) (ppbound px pl c)
  apply (le_sub_iff_add_le.mpr r).trans_eq
  module

end Estimates

namespace Pair
variable (C : Pair T) [NeZero N]

/-- The projection on the short interval decides which direction is charged.
The mismatches are bounded using only short pieces of the Hamiltonian. -/
theorem mismatch (n : ℕ) (h : n+193=N) :
    C.p.V (-64) 64 * C.q.V (n+64) 64 + (1-C.p.V (-64) 64) * C.p.V 0 64 ≤
      (29:ℝ) • C.H (n+64) 127 + (29:ℝ) • C.H (-64) 126 +
      (3/1024:ℝ) • (1:A) := by
  let T₀ := C.p.V (-64) 64
  let R := C.p.V 0 64
  let L := C.q.V (n+64) 64
  let B := C.p.V (n+64) 65
  let D := C.q.V (n+129) 63
  let E := C.q.V 0 63
  have pt : IsStarProjection T₀ := C.p.vP ..
  have pb : IsStarProjection B := C.p.vP ..
  have pl : IsStarProjection L := C.q.vP ..
  have pr : IsStarProjection R := C.p.vP ..
  have pd : IsStarProjection D := C.q.vP ..
  have pe : IsStarProjection E := C.q.vP ..
  have lt' : Commute T₀ L := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have bd : Commute B D := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have te : Commute T₀ E := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have tb : Commute T₀ B := C.p.comVV ..
  have f : ‖B*L‖ ≤ (1/2:ℝ)^11 :=
    C.p_q (i:=n+64) (by omega) (by omega) (by omega) (by omega) (by omega)
  have f' : ‖L*B‖ ≤ (1/2:ℝ)^11 := by
    rw [← norm_star,star_mul,ps pb,ps pl]; exact f
  have k : ‖T₀*D‖ ≤ (1/2:ℝ)^11 := by
    have eq : T₀ = C.p.V (n+129) 64 := by
      unfold T₀
      rw [← T.tn (C.p.V (-64) 64),C.p.shiftV,show (N:ℤ)+(-64)=n+129 by omega]
    rw [eq]
    exact C.p_q (i:=n+129) (by omega) (by omega) (by omega) (by omega) (by omega)
  have v : ‖R*E‖ ≤ (1/2:ℝ)^11 :=
    C.p_q (i:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a := bump pt lt' (negR tb) (nearly_disjoint pl pb f')
  have b := bump pb.one_sub (negL tb.symm) (negLR bd) (nearly_disjoint pt pd k)
  rw [(negR tb).eq] at a
  have c := bump pt.one_sub (negL (show Commute T₀ R from C.p.comVV ..)) (negLR te)
    (nearly_disjoint pr pe v)
  have l : (1-B)*(1-D) ≤ (29:ℝ) • C.H (n+64) 127 := by
    have e := C.ordered_cost (↑n+64) (k:=65) (n:=63) (by omega) (by omega)
    rw [show (n:ℤ)+64+↑(65:ℕ)=n+129 by omega] at e
    exact e
  have r : (1-T₀)*(1-E) ≤ (29:ℝ) • C.H (-64) 126 := by
    have e := C.ordered_cost (-64) (k:=64) (n:=63) (by omega) (by omega)
    rw [show (-64:ℤ)+↑(64:ℕ)=0 by omega] at e
    exact e
  exact (add_le_add (a.trans (add_le_add (b.trans (add_le_add l le_rfl)) le_rfl))
    (c.trans (add_le_add r le_rfl))).trans_eq (by module)

theorem long_arc (n : ℕ) (h : n+193=N) (hn : 1 ≤ n) :
    (1:A) ≤ C.p.V 64 n + C.q.V 64 n +
      ((29:ℝ) • C.H (n+64) 127 + (29:ℝ) • C.H (-64) 126 +
      (3/1024:ℝ) • (1:A)) + (29:ℝ) • C.H 0 (n+127) := by
  let t := C.p.V (-64) 64
  let x := C.p.V 64 n
  let y := C.q.V 64 n
  let l := C.q.V (n+64) 64
  let r := C.p.V 0 64
  let H := (29:ℝ) • C.H 0 (n+127)
  have pt : IsStarProjection t := C.p.vP ..
  have px : IsStarProjection x := C.p.vP ..
  have py : IsStarProjection y := C.q.vP ..
  have pl : IsStarProjection l := C.q.vP ..
  have pr : IsStarProjection r := C.p.vP ..
  have tl : Commute t l := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have xl : Commute x l := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have ty : Commute t y := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have ry : Commute r y := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have th : Commute t H :=
    (C.p.Vcom (fun i hi hk => C.eh_com i (by omega) (by omega))).smul_right _
  have a : (1-x)*(1-l) ≤ H := by
    have e := C.ordered_cost 64 (k:=n) (n:=64) (by omega) (by omega)
    rw [add_comm (64:ℤ)] at e
    apply e.trans
    apply smul_le_smul_of_nonneg_left _ (by norm_num)
    rw [show n+127=64+(n+64-1) by omega,C.Ha 0 64]
    norm_num
    exact C.H_pos (by omega) ..
  have b : (1-y)*(1-r) ≤ H := by
    have e := C.ordered_cost 0 (k:=64) (n:=n) hn (by omega)
    rw [zero_add] at e
    rw [(negLR ry.symm).eq]
    exact e.trans (smul_le_smul_of_nonneg_left (C.H_le (by omega) _ (by omega)) (by norm_num))
  have u := conditioned_cost pt px pl (C.p.comVV ..) tl xl th a
  have v := conditioned_cost pt.one_sub py pr (negL ty) (negL (C.p.comVV ..)) ry.symm (negL th) b
  apply le_trans _ (add_le_add (add_le_add le_rfl (C.mismatch n h)) le_rfl)
  apply le_trans _ ((add_le_add u v).trans_eq _)
  · exact le_of_eq (by abel)
  · rw [sub_mul _ _ H,one_mul]
    abel

theorem long_total (hN : 65536 ≤ N) (n : ℕ) (h : n+193=N) :
    ((1021/1024:ℝ)*N-1158) • (1:A) - (N:ℝ) • C.groundP ≤
      (29*((N:ℝ)+187)) • T.S (C.h0 0) := by
  have a := T.S_mono (C.long_arc n h (by omega))
  simp only [T.S_add,T.S_real,T.S_one,C.sum_H] at a
  have b := C.p.missing_tests 64 n 193 (by omega) h
  have c := C.q.missing_tests 64 n 193 (by omega) h
  have k := a.trans (add_le_add (add_le_add (add_le_add b c) le_rfl) le_rfl)
  have e : (N:ℝ) = (n:ℝ) + 193 := by exact_mod_cast h.symm
  apply sub_nonneg.mp
  apply (sub_nonneg.mpr k).trans_eq
  rw [groundP,e]
  push_cast
  module

/-- At large ring sizes the loss at the ends of the long arc is small. -/
theorem ring_gap_long (hN : 65536 ≤ N) (h : T.S (C.h0 0) * C.groundP = 0) :
    (1/30:ℝ) • (1-C.groundP) ≤ T.S (C.h0 0) := by
  let E := 1-C.groundP
  let K := T.S (C.h0 0)
  have he : IsStarProjection E := C.gp.one_sub
  have hk : IsSelfAdjoint K :=
    (show 0 ≤ K from (T.S_zero.symm.le.trans (T.S_mono (C.h0_pos (by omega) _)))).isSelfAdjoint
  have r := C.long_total hN (N-193) (by omega)
  have g := star_left_conjugate_le_conjugate r E
  have z : E * C.groundP = 0 := by rw [show E=1-C.groundP by rfl,sub_mul,one_mul,pm C.gp,sub_self]
  have right : K * E = K := by rw [show E=1-C.groundP by rfl,mul_sub,mul_one,
    show K*C.groundP=0 from h,sub_zero]
  have left : E * K = K := by simpa only [star_mul,hk.star_eq,ps he] using congrArg star right
  change star E * _ * E ≤ star E * ((29*(N+187):ℝ) • K) * E at g
  rw [ps he,mul_sub E,mul_smul_comm,mul_smul_comm,mul_one,z,smul_zero,sub_zero,smul_mul_assoc,
    pm he,mul_smul_comm,left,smul_mul_assoc,right] at g
  apply le_of_smul_le_smul_left _ (by positivity : (0:ℝ)<29*(N+187))
  rw [smul_smul]
  apply le_trans _ g
  have hn : (65536:ℝ) ≤ N := by exact_mod_cast hN
  exact smul_le_smul_of_nonneg_right (by linarith) he.nonneg

end Pair

namespace JW
variable [NeZero N]

theorem reference_long (hN : 65536 ≤ N) : (1/30:ℝ) • (1-P N) ≤ H N 0 := by
  rw [H_0 (by omega)]
  apply (system (show 1 < N by omega)).ring_gap_long hN
  rw [← H_0]
  exact annihilate (by omega)

end JW

end
end Theory.KitaevStrict
