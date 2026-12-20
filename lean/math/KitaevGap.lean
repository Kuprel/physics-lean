import math.KitaevProjections

/-!
# A gap for the unperturbed ring

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Directed`, `Interface`, `Local`, `Anchor`, `RingGap`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### A weighted comparison at the first failed bond -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

section Reflect

variable {p u x y z : A}

/-- A weighted square for two subspaces interchanged by a reflection.
The coefficient paid on y is the reciprocal of that used on x. -/
theorem weighted_swap (hp : IsStarProjection p) (hx : IsStarProjection x)
    (hy : IsStarProjection y) (hu : u=(2:ℝ) • p - 1) (e : u*x=y*u)
    {t : ℝ} (ht : 0 < t) :
    ((1-t)/2) • x - ((t⁻¹-1)/2) • y ≤ (1-p)*(x+y) := by
  have us : star u = u := by rw [hu,star_sub,star_one,star_smul,star_trivial,ps hp]
  have uu : u*u=1 := by
    rw [hu,sub_mul,mul_sub,one_mul,mul_one,smul_mul_smul_comm,pm hp];module
  have ex : x*u = u*y := by simpa only [star_mul,ps hx,ps hy,us] using congrArg star e
  have w := star_mul_self_nonneg (t • x-u*y)
  rw [star_sub,star_smul,star_trivial,ps hx,star_mul,ps hy, us,
    sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, pm hx, smul_mul_assoc,
    ← mul_assoc x u y, ex, mul_assoc u y y, pm hy, mul_smul_comm, ← e,
    mul_assoc u x x, pm hx, e, mul_assoc y u, ← mul_assoc u u y, uu, one_mul, pm hy] at w
  rw [← e] at w
  apply le_of_smul_le_smul_left _ (show 0 < 2*t by positivity)
  rw [← sub_nonneg]
  apply w.trans_eq
  simp only [hu,smul_sub,smul_smul,mul_add,sub_mul,one_mul,smul_mul_assoc]
  rw [show 2*t*((t⁻¹-1)/2) = 1-t by field_simp]
  module

theorem switch_mul {s t : A} (a : u*x=s*u) (b : u*y=t*u) :
    u*(x*y) = s*t*u := by rw [← mul_assoc,a,mul_assoc,b,mul_assoc]

theorem switch_compl (a : u*x=(1-x)*u) : u*(1-x)=x*u := by
  rw [mul_sub,mul_one,a,sub_mul,one_mul,sub_sub_cancel]

theorem first_pair (hp : IsStarProjection p) (hx : IsStarProjection x)
    (hu : u = (2:ℝ) • p - 1) (e : u*x=(1-x)*u) :
    (13/110:ℝ) • x - (13/84:ℝ) • (1-x) ≤ 1-p := by
  have h := weighted_swap hp hx hx.one_sub hu e (by norm_num : (0:ℝ) < 42/55)
  rw [add_sub_cancel, mul_one,
    show (1-(42:ℝ)/55)/2 = 13/110 by norm_num,
    show (((42:ℝ)/55)⁻¹-1)/2 = 13/84 by norm_num] at h
  exact h

theorem paired (hp : IsStarProjection p) (hx : IsStarProjection x)
    (hy : IsStarProjection y) (h : Commute x y)
    (hu : u = (2:ℝ) • p - 1) (e : u*x=(1-x)*u) (f : u*y=(1-y)*u) :
    (13/110:ℝ) • (x*y) + (1/14:ℝ) • (x*(1-y)) -
      ((1/12:ℝ) • (1-x) + (1/14:ℝ) • ((1-x)*(1-y))) ≤ 1-p := by
  have a := weighted_swap hp (hx.mul hy h) (hx.one_sub.mul hy.one_sub (negLR h))
    hu (switch_mul e f) (by norm_num : (0:ℝ) < 42/55)
  have b := weighted_swap hp (hx.mul hy.one_sub (negR h)) (hx.one_sub.mul hy (negL h))
    hu (switch_mul e (switch_compl f)) (by norm_num : (0:ℝ) < 6/7)
  apply le_trans _ ((add_le_add a b).trans_eq ?_)
  · apply le_of_eq
    simp only [sub_mul,mul_sub,mul_one,one_mul]
    module
  · rw [← mul_add, show x*y+(1-x)*(1-y)+(x*(1-y)+(1-x)*y) = 1 by noncomm_ring,mul_one]

theorem paired_bound (hp : IsStarProjection p) (hx : IsStarProjection x)
    (hy : IsStarProjection y) (hz : IsStarProjection z) (h : Commute x y)
    (k : Commute x z) (l : Commute y z) (g : Commute p z)
    (hu : u = (2:ℝ) • p - 1) (e : u*x=(1-x)*u) (f : u*y=(1-y)*u) :
    (13/110:ℝ) • (x*y*z) + (1/14:ℝ) • (x*(1-y)*z) -
      ((1/12:ℝ) • (1-x) + (1/14:ℝ) • ((1-x)*(1-y))) ≤ (1-p)*z := by
  let b := (1/12:ℝ) • (1-x) + (1/14:ℝ) • ((1-x)*(1-y))
  have hb : 0 ≤ b := add_nonneg (smul_nonneg (by norm_num) hx.one_sub.nonneg)
    (smul_nonneg (by norm_num) (hx.one_sub.mul hy.one_sub (negLR h)).nonneg)
  have bc : Commute b z := ((negL k).smul_left _).add_left
    (((negL k).mul_left (negL l)).smul_left _)
  have r := mul_ord' hz ((((k.mul_left l).smul_left _).add_left
    ((k.mul_left (negL l)).smul_left _)).sub_left bc) (negL g) (paired hp hx hy h hu e f)
  rw [sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc] at r
  exact (sub_le_sub_left (bc.eq.le.trans (ord_self hz bc.symm hb)) _).trans r

end Reflect

namespace Pair
variable (C : Pair T)

def fail (a : ℤ) (j : ℕ) := C.q.V a j * (1-C.q.e (a+j))

def reserve (a : ℤ) (j : ℕ) :=
  (1/12:ℝ) • C.fail a j + (1/14:ℝ) • (C.fail a j * (1-C.q.e (a+j+1)))

theorem failP (a : ℤ) (j : ℕ) : IsStarProjection (C.fail a j) :=
  (C.q.vP ..).mul (C.q.proj _).one_sub (negR (C.q.comV ..))

theorem failC (a : ℤ) (j : ℕ) (i : ℤ) : Commute (C.fail a j) (1-C.q.e i) :=
  negR ((C.q.comV ..).mul_left (negL (C.q.com ..)))

theorem reserve_nn (a : ℤ) (j : ℕ) : 0 ≤ C.reserve a j := by
  have t := C.failP a j
  exact add_nonneg (smul_nonneg (by norm_num) t.nonneg)
    (smul_nonneg (by norm_num) (t.mul (C.q.proj _).one_sub (C.failC ..)).nonneg)

theorem reserve_le (a : ℤ) (j : ℕ) : C.reserve a j ≤ (13/84:ℝ) • C.fail a j := by
  have c := C.failC a j (a+j+1)
  have f := c.eq.le.trans (ord_self (C.q.proj _).one_sub c.symm (C.failP a j).nonneg)
  exact (add_le_add le_rfl (smul_le_smul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 1/14))).trans_eq
    (by module)

theorem first_bond (hN : 2 < N) (a : ℤ) :
    (13/110:ℝ) • C.fail a 1 - (13/84:ℝ) • C.fail a 0 ≤ C.h0 a := by
  have g : Commute (C.p.e a) (1-C.q.e (a+1)) :=
    negR (C.distant (by omega) (by omega))
  have k := negR (C.q.com a (a+1))
  have f := first_pair (C.p.proj _) (C.q.proj _) rfl (C.flip₀ a)
  have r := mul_ord' (C.q.proj (a+1)).one_sub
    ((k.smul_left _).sub_left ((negL k).smul_left _)) (negL g) f
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc] at r
  have t := (negL k).eq.le.trans
    (ord_self (C.q.proj _).one_sub (negL k).symm (C.q.proj _).one_sub.nonneg)
  simp only [fail,Cells.V0,Cells.V1,Nat.cast_one,Nat.cast_zero,add_zero,one_mul,h0]
  exact (sub_le_sub_left (smul_le_smul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 13/84)) _).trans r

theorem bond (a : ℤ) (j : ℕ) (h : j+2 < N) :
    (13/110:ℝ) • C.fail a (j+2) +
      (1/14:ℝ) • (C.fail a (j+1) * (1-C.q.e (a+j+1+1))) -
      C.reserve a j ≤ C.h0 (a+j+1) := by
  let i : ℤ := a+j
  let Q := C.q.V a j
  have c (r : ℤ) : Commute Q (C.q.e r) := C.q.comV ..
  have d : Commute Q (C.p.e (i+1)) := C.right_com a (by omega)
  have l := negR (c (i+1+1))
  have g : Commute (C.p.e (i+1)) (1-C.q.e (i+1+1)) := negR (C.distant (by omega) (by omega))
  have r := paired_bound (C.p.proj (i+1)) (C.q.proj i) (C.q.proj (i+1))
    (C.q.proj (i+1+1)).one_sub (C.q.com ..) (negR (C.q.com ..))
    (negR (C.q.com ..)) g rfl (C.flip₁ i) (C.flip₀ (i+1))
  have cl := (negR d).mul_right l
  have v := mul_ord (C.q.vP a j)
    ((((((c i).mul_right (c (i+1))).mul_right l).smul_right _).add_right
      ((((c i).mul_right (negR (c (i+1)))).mul_right l).smul_right _)).sub_right
      (((negR (c i)).smul_right _).add_right (((negR (c i)).mul_right
        (negR (c (i+1)))).smul_right _))) cl r
  have e := v.trans (ord_self (C.q.vP ..) cl (C.h0_pos (by omega) (i+1)))
  rw [mul_sub _ _ (_ + _),mul_add,mul_add]
    at e
  simp only [fail,reserve, Cells.VS,Nat.cast_add,Nat.cast_one,add_assoc, i,
    mul_smul_comm,mul_assoc,h0, show (↑(2:ℕ):ℤ)=1+1 by norm_num] at e ⊢
  exact e

theorem count_succ (a : ℤ) (j : ℕ) :
    1-C.q.V a (j+1) = 1-C.q.V a j + C.fail a j := by
  rw [Cells.VS,fail,mul_sub,mul_one];abel

/-- The last two possible first failures retain a positive credit. This
pays for the only negative terms when another bond is appended. -/
theorem open_credit (a : ℤ) (j : ℕ) (h : j+2 < N) :
    (23/660:ℝ) • (1-C.q.V a (j+2)) +
      (1/12:ℝ) • C.fail a (j+1) + C.reserve a j ≤ C.pinned a (j+2) := by
  induction j with
  | zero =>
    have e : C.fail a 0 = 1-C.q.e a := by simp [fail]
    have q := C.first_bond (by omega) a
    have v : (23/660:ℝ) • C.fail a 0 + (13/84:ℝ) • C.fail a 0 + C.reserve a 0 ≤
        1-C.q.e a := by
      apply (add_le_add le_rfl (C.reserve_le a 0)).trans
      rw [← add_smul,← add_smul,← e]
      exact (smul_le_smul_of_nonneg_right (by norm_num :
        (23/660:ℝ)+13/84+13/84 ≤ 1) (C.failP a 0).nonneg).trans_eq (one_smul ..)
    rw [pinned,show 0+2-1=1 by rfl,show C.H a 1=C.h0 a by simp [H],
      C.count_succ a 1,Cells.V1,← e]
    rw [← e] at v
    exact le_trans (le_of_eq (by module)) (add_le_add v q)
  | succ j ih =>
    rw [pinned,show j+1+2-1=j+1+1 by omega,C.Hs,← add_assoc,
      show a+↑(j+1:ℕ) = a+j+1 by omega]
    have q := ih (by omega)
    rw [pinned,show j+2-1=j+1 by omega] at q
    rw [show j+1+2=j+2+1 by omega, C.count_succ a (j+2),
      show C.reserve a (j+1) = (1/12:ℝ) • C.fail a (j+1) +
        (1/14:ℝ) • (C.fail a (j+1) * (1-C.q.e (a+j+1+1))) by
        rw [reserve,Nat.cast_succ,← add_assoc]]
    apply le_trans _ (add_le_add q (C.bond a j (by omega)))
    exact le_of_eq (by module)

theorem directed_gap (a : ℤ) (n : ℕ) (h : 1 ≤ n) (k : n < N) :
    (23/660:ℝ) • (1-C.q.V a n) ≤ C.pinned a n := by
  rcases n with _|_|j
  · omega
  · rw [Cells.V1,pinned,Nat.sub_self,H0,add_zero]
    exact (smul_le_smul_of_nonneg_right (by norm_num : (23/660:ℝ) ≤ 1)
      (C.q.proj _).one_sub.nonneg).trans_eq (one_smul ..)
  · apply le_trans _ (C.open_credit a j k)
    exact le_trans (le_add_of_nonneg_right (smul_nonneg (by norm_num)
      (C.failP ..).nonneg)) (le_add_of_nonneg_right (C.reserve_nn ..))

end Pair

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Directed interface cost on an arbitrary interval -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

namespace Pair
variable (C : Pair T) [NeZero N]

theorem zone_any {k n w : ℕ} (h : k+n ≤ w+256) (hn : 1 ≤ n) (hN : w+256 < N) :
    (1-C.p.V 0 k)*(1-C.q.V k n) ≤ (29:ℝ) • C.H 0 (w+255) := by
  have b : C.PinnedBound (N-1) (1/29) := by
    intro i j hj hj'
    exact (smul_le_smul_of_nonneg_right (by norm_num : (1/29:ℝ) ≤ 23/660)
      (C.q.vP ..).one_sub.nonneg).trans (C.directed_gap i j hj (by omega))
  have z := C.zone 0 (k:=k) (n:=n) (by omega) hn (by omega) (by norm_num) b
  rw [zero_add] at z
  apply le_of_smul_le_smul_left _ (by norm_num : (0:ℝ)<1/29)
  rw [smul_smul, show (1/29:ℝ)*29=1 by norm_num, one_smul]
  exact z.trans (C.H_le (by omega) 0 (by omega))

theorem wide_com {k n : ℕ} (h : k+n < N) : Commute (C.p.V 0 k) (C.q.V k n) :=
  C.p.Vcom fun i hi hk => C.ep_com _ (by omega) (by omega)

variable (w : ℕ)
/-- Even the untranslated local comparison suffices, up to a difference of
endpoint projections and a tiny scalar. -/
theorem mid_cost (hw : 1 ≤ w) (hN : w+256 < N) :
    C.D 128 w ≤ (C.p.V 0 128 - C.p.V 0 (w+129)) +
        (29:ℝ) • C.H 0 (w+255) := by
  let L := C.p.V 0 128
  let Z := C.p.V 128 (w+1)
  let X := C.q.V 128 w
  let E := C.D 128 w
  have hx : Commute L X := C.wide_com (k:=128) (n:=w) (by omega)
  have hz : Commute L Z := C.p.comVV ..
  have he : Commute L E :=
    negR (hx.add_right ((((negR hx).mul_right hz).mul_right (negR hx)).smul_right _))
  have hL : IsStarProjection L := C.p.vP ..
  have ez : E ≤ 1-Z := sub_le_sub_left (C.wp 128 hw) _
  have ex : E ≤ 1-X := sub_le_sub_left (C.wq 128 hw) _
  have cl := mul_ord hL he (negR hz) ez
  have cr := mul_ord hL.one_sub (negL he) (negLR hx) ex
  have t : L * Z = C.p.V 0 (w+129) := by
    unfold L Z; rw [show w+129 = 128+(w+1) by omega, C.p.Vadd 0 128 (w+1)]; norm_num
  rw [mul_sub, mul_one, t] at cl
  calc
    _ = L * E + (1-L) * E := by rw [sub_mul, one_mul, add_sub_cancel]
    _ ≤ _ := add_le_add cl (cr.trans (C.zone_any (k:=128) (n:=w) (by omega) hw hN))

theorem end_cost (hN : w+256 < N) :
    C.p.V ↑(w+129:ℕ) 128 ≤ C.p.V 0 (w+129) +
        ((29:ℝ) • C.H 0 (w+255) + (2*(1/2:ℝ)^60) • (1:A)) := by
  let R := C.p.V ↑(w+129:ℕ) 128
  let F := C.q.V ↑(w+129:ℕ) 127
  let L := C.p.V 0 (w+129)
  have hR : IsStarProjection R := C.p.vP ..
  have hF : IsStarProjection F := C.q.vP ..
  have hL : IsStarProjection L := C.p.vP ..
  have g : Commute L F := C.wide_com (by omega)
  have h : Commute L R := C.p.comVV ..
  have c : ‖R*F‖ ≤ (1/2:ℝ)^60 :=
    C.p_q (i:=↑(w+129:ℕ)) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e := leR (hR.isSelfAdjoint.add hF.isSelfAdjoint) (ppbound hR hF c)
  have e' : R ≤ (1-F)+(2*(1/2:ℝ)^60) • (1:A) := by
    apply (le_sub_iff_add_le.mpr e).trans_eq
    module
  have k := mul_ord hL.one_sub (negL h)
    ((negLR g).add_right ((Commute.one_right _).smul_right _)) e'
  rw [mul_add,mul_smul_comm,mul_one] at k
  have z := C.zone_any (k:=w+129) (n:=127) (by omega) (by omega) hN
  have r : L * R ≤ L := h.eq.le.trans (ord_self hR h.symm hL.nonneg)
  calc
    _ = L * R + (1-L) * R := by rw [sub_mul,one_mul,add_sub_cancel]
    _ ≤ _ := add_le_add r (k.trans (add_le_add z
      (smul_le_smul_of_nonneg_left hL.one_sub.le_one (by positivity))))

def endpoint := C.p.V 0 128 - C.p.V ↑(w+129:ℕ) 128
def remainder := (C.endpoint w) - C.D 0 (w+256) * (C.endpoint w) * C.D 0 (w+256)

theorem local_upper (hw : 1 ≤ w) (hN : w+256 < N) :
    C.D 128 w ≤ (C.endpoint w) + (58:ℝ) • C.H 0 (w+255) +
       (2*(1/2:ℝ)^60) • (1:A) := by
  have f := C.end_cost w hN
  apply (C.mid_cost w hw hN).trans
  have k := sub_le_sub_left (sub_le_iff_le_add.mpr f) (C.p.V 0 128)
  apply (add_le_add k le_rfl).trans_eq
  unfold endpoint
  module

theorem annih_open (hN : w+256 < N) : C.H 0 (w+255) * C.W 0 (w+256) = 0 := by
  rw [H, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have ih := Finset.mem_range.mp hi
  unfold W h0
  apply u_zero
  · have h : Commute (1-C.p.e (0+i)) (1-C.q.e (0+i+1)) :=
      negLR (C.distant (by omega) (by omega))
    rw [h.eq, mul_assoc, sub_mul _ _ (C.p.V ..), one_mul,
        pmR (C.p.vP ..) (C.p.proj _) (C.p.v_le_e (by omega) (by omega)), sub_self, mul_zero]
  · rw [mul_assoc, sub_mul _ _ (C.q.V ..), one_mul,
        pmR (C.q.vP ..) (C.q.proj _) (C.q.v_le_e (by omega) (by omega)), sub_self, mul_zero]

theorem compress (hw : 1 ≤ w) (hN : w+256 < N) :
    C.D 128 w ≤ (0-(C.remainder w))+(C.endpoint w) + (58:ℝ) • C.H 0 (w+255) +
       (2*(1/2:ℝ)^60) • C.D 0 (w+256) := by
  let P := C.D 0 (w+256)
  let Y := C.H 0 (w+255)
  have hp : IsStarProjection P := C.dP _ (by omega)
  have he : IsStarProjection (C.D 128 w) := C.dP _ (by omega)
  have le : C.D 128 w ≤ P := C.d_le (by omega) (by omega) (by omega)
  have hy : Y * P = Y := by rw [show P = 1-C.W 0 (w+256) from rfl, mul_sub, mul_one, C.annih_open w hN, sub_zero]
  have h' : P * Y = Y := by
    have hs : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg (C.H_pos (by omega) 0 (w+255))
    simpa only [star_mul, ps hp, hs.star_eq] using congrArg star hy
  have u := star_left_conjugate_le_conjugate (C.local_upper w hw hN) P
  rw [ps hp, pmR he hp le, pmL he hp le, mul_add, mul_add, mul_smul_comm, h',
    mul_smul_comm, mul_one, add_mul, add_mul, smul_mul_assoc, hy, smul_mul_assoc,
    pm hp] at u
  rw [remainder, zero_sub, neg_sub, sub_add_cancel]
  exact u

theorem end_shift : T.S (C.endpoint w) = 0 := by
  have h := T.S_t ↑(w+129:ℕ) (C.p.V 0 128)
  rw [Cells.shiftV, add_zero] at h
  rw [endpoint, Shift.S_sub, h, sub_self]

theorem rem_sum : T.S (C.remainder w) * C.groundP = 0 := by
  rw [remainder, Shift.S_sub, C.end_shift, zero_sub, neg_mul, Shift.S, Finset.sum_mul]
  rw [Finset.sum_eq_zero, neg_zero]
  intro i _
  rw [← C.g_shift (i : ℤ), ← map_mul, mul_assoc, C.kill _ (by omega), mul_zero, map_zero]

theorem rem_self : IsSelfAdjoint (C.remainder w) := by
  have h : IsSelfAdjoint (C.endpoint w) := (C.p.vP ..).isSelfAdjoint.sub (C.p.vP ..).isSelfAdjoint
  have p := C.dP 0 (by omega : 1 ≤ w+256)
  apply h.sub
  rw [isSelfAdjoint_iff, star_mul, star_mul, h.star_eq, ps p, mul_assoc]

theorem rem_norm (hN : w+256 < N) : ‖(C.remainder w)‖ ≤ (1/2:ℝ)^55 := by
  let W := C.W 0 (w+256)
  let B := (C.endpoint w)
  have a : B * C.p.V 0 (w+256+1) = 0 := by
    have x := pmR (C.p.vP 0 (w+256+1)) (C.p.vP 0 128) (C.p.v_le (by omega) (by omega))
    have y := pmR (C.p.vP 0 (w+256+1)) (C.p.vP ↑(w+129:ℕ) 128) (C.p.v_le (by omega) (by omega))
    unfold B
    rw [endpoint, sub_mul, x, y, sub_self]
  have b : ‖B * C.q.V 0 (w+256)‖ ≤ 2 * (1/2:ℝ)^60 := by
    unfold B endpoint
    rw [sub_mul, two_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (C.p_q (i:=0) (by omega) (by omega) (by omega) (by omega) (by omega))
      (C.p_q (i:=↑(w+129:ℕ)) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have v : ‖B*W‖ ≤ 5 * (2 * (1/2:ℝ)^60) :=
    u_small (C.q.vP ..) (ov0 _ _) (ov1 _ (by omega : 1 ≤ w+256))
      (by rw [a,norm_zero]; positivity) b (C.p.vP ..)
  have hp : IsStarProjection W := C.wP _ (by omega)
  have hs : IsSelfAdjoint B := (C.p.vP ..).isSelfAdjoint.sub (C.p.vP ..).isSelfAdjoint
  have t : ‖W*B‖ = ‖B*W‖ := by simpa only [star_mul, ps hp, hs.star_eq] using norm_star (B*W)
  have e : (C.remainder w) = W*B + (1-W)*(B*W) := by
    change B - (1-W)*B*(1-W) = _
    noncomm_ring
  rw [e]
  exact (norm_add_le ..).trans ((add_le_add (t.le.trans v)
    ((pn_mul hp.one_sub _).trans v)).trans (by norm_num))

theorem sum_h0 (a : ℤ) : T.S (C.h0 a) = T.S (C.h0 0) := by
  have e : T.t a (C.h0 0) = C.h0 a := by
    simp only [h0, map_mul, map_sub, map_one, Cells.shift, add_zero, zero_add]
  rw [← e, T.S_t]

theorem sum_H (a : ℤ) (n : ℕ) :
    T.S (C.H a n) = (n:ℝ) • T.S (C.h0 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Hs, T.S_add, ih, C.sum_h0 (a+n), Nat.cast_succ, add_smul, one_smul]

/-- Remainder after compressing the telescoping endpoint difference. -/
def defect := (2*(1/2:ℝ)^60) • C.D 0 (w+256) - C.remainder w

theorem defect_self : IsSelfAdjoint (C.defect w) :=
  ((IsSelfAdjoint.all _).smul (C.dP 0 (by omega)).isSelfAdjoint).sub (C.rem_self w)

theorem defect_norm (hN : w+256 < N) : ‖C.defect w‖ ≤ (1/2:ℝ)^54 := by
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (pn (C.dP _ (by omega))) (by positivity))
    (C.rem_norm w hN)).trans (by norm_num)

theorem defect_sum : T.S (C.defect w) * C.groundP = 0 := by
  rw [defect,T.S_sub,sub_mul,C.rem_sum,sub_zero,T.S_real,smul_mul_assoc,Shift.S,Finset.sum_mul]
  rw [Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [← C.g_shift (i:ℤ),← map_mul,C.kill _ (by omega),map_zero]

theorem block_cost (hw : 1 ≤ w) (hN : w+256 < N) :
    T.S (C.D 0 w) ≤ T.S (C.defect w) + (58*(↑(w+255:ℕ):ℝ)) • T.S (C.h0 0) := by
  have f := T.S_mono (C.compress w hw hN)
  rw [T.S_add,T.S_add,T.S_add,T.S_sub,T.S_zero,zero_sub,C.end_shift,add_zero,
    T.S_real, T.S_real, sum_H,C.d_sum] at f
  rw [defect,T.S_sub,T.S_real]
  exact f.trans_eq (by module)

end Pair

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Restricting an operator to a local vacuum sector -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

/-- Multiplication by a product of occupation tests has the same norm
as multiplication by the global vacuum, if unused cells can be flipped. -/
structure Frame (C : Cells T) (u : ℤ → A) : Prop where
  sa : ∀ i, star (u i) = u i
  sq : ∀ i, u i * u i = 1
  flip : ∀ i, u i * C.e i * u i = 1 - C.e i
  other : ∀ i j, ¬ Int.ModEq N i j → Commute (u i) (C.e j)
  single : ∀ x : A, ∃ c : ℂ, C.vac*x*C.vac = c • C.vac

structure System (T : Shift N A) extends Pair T where
  u : ℤ → A
  us : ∀ (i j : ℤ), T.t i (u j) = u (i+j)
  fz : Frame p u
  fx : Frame q u

variable [PartialOrder A] [StarOrderedRing A]

theorem flip_norm {x p u : A} (hp : IsStarProjection p)
    (su : star u = u) (f : u*p*u=1-p)
    (h : Commute p x) (g : Commute u x) : ‖x‖ ≤ ‖x*p‖ := by
  let z := star x * x
  let d := ‖x*p‖ * ‖x*p‖
  have c : Commute p z := (Commute.star_right (by rw [ps hp]; exact h)).mul_right h
  have a : Commute u z := (Commute.star_right (by rw [su]; exact g)).mul_right g
  have k : z*p = star (x*p)*(x*p) := by
    rw [star_mul, ps hp, ← mul_assoc, mul_assoc p (star x) x]
    change z*p = p*z*p
    rw [c.eq, mul_assoc z p p, pm hp]
  have m : z*p ≤ d • p := by
    apply leP _ hp (by rw [mul_assoc, pm hp]) (by rw [k, CStarRing.norm_star_mul_self])
    rw [k]
    exact IsSelfAdjoint.of_nonneg (star_mul_self_nonneg _)
  have n := star_right_conjugate_le_conjugate m u
  rw [su, ← mul_assoc, a.eq, mul_assoc z, mul_assoc z, f, mul_smul_comm, smul_mul_assoc, f] at n
  have l : z ≤ d • (1:A) := by
    simpa only [← mul_add, ← smul_add, add_sub_cancel, mul_one] using add_le_add m n
  have v := (CStarAlgebra.norm_le_iff_le_algebraMap z (show 0 ≤ d by dsimp [d]; positivity)
    (star_mul_self_nonneg _)).mpr (by rw [Algebra.algebraMap_eq_smul_one]; exact l)
  change ‖star x * x‖ ≤ ‖x*p‖ * ‖x*p‖ at v
  rw [CStarRing.norm_star_mul_self] at v
  nlinarith [norm_nonneg (x*p)]

namespace Frame
variable {C : Cells T} {u : ℤ → A}

theorem restrict_norm (F : Frame C u) {a : ℤ} {m : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a m i → Commute (C.e i) x ∧ Commute (u i) x)
    (h : m ≤ N) : ‖x * C.V a m‖ ≤ ‖x*C.V a N‖ := by
  have step (n : ℕ) (hn : m ≤ n) (hn' : n < N) :
      ‖x * C.V a n‖ ≤ ‖x*C.V a (n+1)‖ := by
    obtain ⟨l,k⟩ := loc (a+n) (out_after (by omega) (by omega))
    have b : Commute (u (a+n)) (C.V a n) :=
      (C.Vcom fun j hj hk => (F.other _ _ (fun w => mod_ne hk (by omega) w.symm)).symm).symm
    rw [Cells.VS, ← mul_assoc]
    exact flip_norm (C.proj _) (F.sa _) (F.flip _)
      (l.mul_right (C.comV ..).symm) (k.mul_right b)
  have grow (n : ℕ) (hn : m ≤ n) (hh : n ≤ N) :
      ‖x * C.V a m‖ ≤ ‖x*C.V a n‖ := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (ih (by omega)).trans (step n hn hh)
  exact grow N h le_rfl

theorem to_vac [NeZero N] (F : Frame C u) {a : ℤ} {m : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a m i → Commute (C.e i) x ∧ Commute (u i) x) :
    ‖x*C.V a m‖ ≤ ‖x*C.vac‖ := by
  rcases le_total m N with h|h
  · exact (F.restrict_norm loc h).trans_eq (by rw [C.v_full _ le_rfl])
  · rw [C.v_full _ h]

end Frame

namespace System

variable (S : System T)

/-- Support tested by both families of cells and their common flips. -/
def Near (a : ℤ) (n : ℕ) (x : A) : Prop :=
  ∀ i, ¬ inside N a n i →
    Commute (S.p.e i) x ∧ Commute (S.q.e i) x ∧ Commute (S.u i) x

namespace Near
variable {S : System T} {a b : ℤ} {m n : ℕ} {x y : A}

theorem mono (hx : S.Near a m x) (lo : b ≤ a) (hi : a+m ≤ b+n) : S.Near b n x :=
  fun i h => hx i (fun e => h (inside_mono lo hi e))

theorem add (hx : S.Near a m x) (hy : S.Near a m y) : S.Near a m (x+y) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  obtain ⟨u',v',w'⟩ := hy i h
  exact ⟨u.add_right u', v.add_right v', w.add_right w'⟩

theorem sub (hx : S.Near a m x) (hy : S.Near a m y) : S.Near a m (x-y) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  obtain ⟨u',v',w'⟩ := hy i h
  exact ⟨u.sub_right u', v.sub_right v', w.sub_right w'⟩

theorem mul (hx : S.Near a m x) (hy : S.Near a m y) : S.Near a m (x*y) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  obtain ⟨u',v',w'⟩ := hy i h
  exact ⟨u.mul_right u', v.mul_right v', w.mul_right w'⟩

theorem real (hx : S.Near a m x) (b : ℝ) : S.Near a m (b • x) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  exact ⟨u.smul_right b,v.smul_right b,w.smul_right b⟩

theorem one : S.Near a m 1 :=
  fun _ _ => ⟨Commute.one_right _,Commute.one_right _,Commute.one_right _⟩

theorem adj (hx : S.Near a m x) : S.Near a m (star x) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  exact ⟨Commute.star_right (by rw [ps (S.p.proj _)]; exact u),
    Commute.star_right (by rw [ps (S.q.proj _)]; exact v),
    Commute.star_right (by rw [S.fz.sa]; exact w)⟩

theorem shift (hx : S.Near a m x) (d : ℤ) : S.Near (d+a) m (T.t d x) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx (i-d) (mt (inside_shift d).mpr h)
  have a' := u.map (T.t d)
  have b' := v.map (T.t d)
  have c' := w.map (T.t d)
  simpa only [Cells.shift, S.us, add_sub_cancel] using And.intro a' (And.intro b' c')

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ k ∈ s, S.Near a m (f k)) :
    S.Near a m (∑ k ∈ s, f k) :=
  fun i hi => ⟨Commute.sum_right _ _ _ (fun k hk => (h k hk i hi).1),
    Commute.sum_right _ _ _ (fun k hk => (h k hk i hi).2.1),
    Commute.sum_right _ _ _ (fun k hk => (h k hk i hi).2.2)⟩

theorem z (hx : S.Near a m x) (i : ℤ) (h : ¬ inside N a m i) :
    Commute (S.p.e i) x ∧ Commute (S.u i) x := ⟨(hx i h).1,(hx i h).2.2⟩

theorem X (hx : S.Near a m x) (i : ℤ) (h : ¬ inside N a m i) :
    Commute (S.q.e i) x ∧ Commute (S.u i) x := (hx i h).2

end Near

theorem near_p {a i : ℤ} {m : ℕ} (lo : a+1 ≤ i) (hi : i+1 < a+m) :
    S.Near a m (S.p.e i) := by
  intro j h
  have x : ¬Int.ModEq N j i := fun g => h ⟨i,by omega,by omega,g⟩
  have y : ¬Int.ModEq N i (j+1) := by
    intro g
    exact h ⟨i-1,by omega,by omega,by simpa using g.symm.sub_right 1⟩
  exact ⟨S.p.com j i,(S.far _ _ (fun g => x g.symm) y).symm,S.fz.other _ _ x⟩

theorem near_q {a i : ℤ} {m : ℕ} (lo : a+1 ≤ i) (hi : i+1 < a+m) :
    S.Near a m (S.q.e i) := by
  intro j h
  have x : ¬Int.ModEq N j i := fun g => h ⟨i,by omega,by omega,g⟩
  have y : ¬Int.ModEq N j (i+1) := fun g => h ⟨i+1,by omega,hi,g⟩
  exact ⟨S.far _ _ x y,S.q.com j i,S.fx.other _ _ x⟩

/-- A bound uniform in the choice of the two product sectors. -/
def IsOne (C : Cells T) := C = S.p ∨ C = S.q

theorem near_cell {C : Cells T} (k : S.IsOne C) {a i : ℤ} {m : ℕ}
    (lo : a+1 ≤ i) (hi : i+1 < a+m) : S.Near a m (C.e i) := by
  rcases k with rfl|rfl
  · exact S.near_p lo hi
  · exact S.near_q lo hi

theorem near_cells {C : Cells T} (k : S.IsOne C) {a i : ℤ} {m n : ℕ}
    (lo : a+1 ≤ i) (hi : i+n+1 ≤ a+m) : S.Near a m (C.V i n) := by
  induction n with
  | zero => exact .one
  | succ n ih =>
    rw [Cells.VS]
    exact (ih (by omega)).mul (S.near_cell k (by omega) (by omega))

theorem near_D {a i : ℤ} {m n : ℕ}
    (lo : a+1 ≤ i) (hi : i+n+2 ≤ a+m) : S.Near a m (S.D i n) := by
  have z := S.near_cells (C := S.p) (Or.inl rfl) (n := n+1) (m := m) lo (by omega)
  have q := S.near_cells (C := S.q) (Or.inr rfl) (n := n) (m := m) lo (by omega)
  have v : S.Near a m (1-S.q.V i n) := Near.one.sub q
  exact Near.one.sub (q.add (((v.mul z).mul v).real _))

theorem near_defect {w : ℕ} :
    S.Near (-1) (w+259) (S.defect w) := by
  have E : S.Near (-1) (w+259) (S.endpoint w) :=
    (S.near_cells (C:=S.p) (Or.inl rfl) (by omega) (by omega)).sub
    (S.near_cells (C:=S.p) (Or.inl rfl) (by omega) (by omega))
  have D : S.Near (-1) (w+259) (S.D 0 (w+256)) := S.near_D (by omega) (by omega)
  exact (D.real _).sub (E.sub ((D.mul E).mul D))

end System

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Anchoring a defect at one cell -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

theorem Shift.S_reverse (T : Shift N A) (x : A) :
    T.S x = ∑ j ∈ Finset.range N, T.t (-(j:ℤ)) x := by
  rw [← T.S_t (1-N), Shift.S, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [T.add, show (↑(N-1-j) : ℤ)+(1-N) = -(j:ℤ) by omega]

theorem shifted_sum (T : Shift N A) (x : A) (j : ℕ) :
    let w := ∑ k ∈ Finset.range j, T.t (-((k:ℤ)+1)) x
    w - T.t 1 w = T.t (-(j:ℤ)) x - x := by
  dsimp only
  rw [map_sum, ← Finset.sum_sub_distrib]
  convert Finset.sum_range_sub (fun k : ℕ => T.t (-(k:ℤ)) x) j using 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [T.add, Nat.cast_add, Nat.cast_one, show (1:ℤ)+-(k+1) = -k by omega]
  · simp

namespace Cells
variable (C : Cells T)

def mark (a : ℤ) (j : ℕ) := C.V a j * (1-C.e (a+j))
def flag (a : ℤ) (n : ℕ) := C.V (a-n) n * (1-C.e a)

theorem markP (a : ℤ) (j : ℕ) : IsStarProjection (C.mark a j) :=
  (C.vP ..).mul (C.proj _).one_sub (negR (C.comV ..))

theorem flagP (a : ℤ) (n : ℕ) : IsStarProjection (C.flag a n) :=
  (C.vP ..).mul (C.proj _).one_sub (negR (C.comV ..))

theorem mark_sum (a : ℤ) (n : ℕ) : ∑ j ∈ Finset.range n, C.mark a j = 1-C.V a n := by
  convert Finset.sum_range_sub' (C.V a) n using 1
  · exact Finset.sum_congr rfl fun j _ => by rw [mark, mul_sub, mul_one, VS]
  · rw [V0]

theorem flag_norm (a : ℤ) (n : ℕ) (x : A) :
    ‖C.flag a n * x‖ ≤ ‖(1-C.e a) * x‖ := by
  rw [flag, mul_assoc]
  exact pn_mul (C.vP ..) _

variable [NeZero N] [PartialOrder A] [StarOrderedRing A]

theorem a_vac (i : ℤ) : C.e i * C.vac = C.vac :=
  (C.comV 0 N i).eq.symm.trans (C.absorb_mod inside_full)

theorem v_vac (a : ℤ) (n : ℕ) : C.V a n * C.vac = C.vac :=
  pmR C.vP_all (C.vP ..) (C.vac_le a n)

theorem vac_mark (a : ℤ) (n : ℕ) : C.vac * C.mark a n = 0 := by
  have t : C.vac * C.V a n = C.vac := pmL C.vP_all (C.vP ..) (C.vac_le a n)
  rw [mark, ← mul_assoc, t, mul_sub, mul_one, show C.vac*C.e (a+n) = C.vac from
    C.absorb_mod inside_full, sub_self]

theorem a_vanish (a : ℤ) {x : A} (h : Commute (C.e a) x) :
    (1-C.e a)*x*C.vac = 0 := by
  rw [(negL h).eq, mul_assoc, sub_mul, one_mul, C.a_vac, sub_self, mul_zero]

theorem cell_shift_com {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (j d : ℤ) (h : ¬ inside N (d+a) n j) :
    Commute (C.e j) (T.t d x) := by
  simpa only [C.shift,add_sub_cancel] using (loc _ (mt (inside_shift d).mpr h)).map (T.t d)

theorem cell_hit {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (g : 2*n ≤ N) (j : ℕ) (h : j < n) :
    C.flag a n * T.t (-j : ℤ) x * C.vac = T.t (-j : ℤ) (C.mark a j * x) * C.vac := by
  let b := a - (n:ℤ)
  let v := C.V b (n-j)
  have l : Commute v (T.t (-(j:ℤ)) x) := by
    apply C.Vcom
    intro i hi hk
    exact C.cell_shift_com loc _ _ (out_before (by omega) (by omega))
  have k : Commute v (T.t (-(j:ℤ)) (C.mark a j)) := by
    rw [mark, map_mul, C.shiftV, map_sub, map_one, C.shift]
    exact (C.comVV ..).mul_right (negR (C.comV ..))
  have r : C.flag a n = v * T.t (-(j:ℤ)) (C.mark a j) := by
    rw [mark, map_mul, C.shiftV, map_sub, map_one, C.shift,
      show (-(j:ℤ))+(a+j) = a by omega, ← mul_assoc,
      show -(j:ℤ)+a = b+(↑(n-j):ℤ) by unfold b; omega]
    unfold v
    rw [← C.Vadd,Nat.sub_add_cancel (by omega : j ≤ n)]
    rfl
  rw [r, k.eq, mul_assoc _ v, l.eq, mul_assoc, mul_assoc _ v, show v*C.vac=C.vac from C.v_vac _ _, map_mul, mul_assoc]

theorem all_hits {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (g : 2*n ≤ N) :
    C.flag a n * T.S x * C.vac =
      ∑ j ∈ Finset.range n, T.t (-j : ℤ) (C.mark a j * x) * C.vac := by
  rw [Shift.S_reverse, Finset.mul_sum, Finset.sum_mul]
  have b : Finset.range n ⊆ Finset.range N := Finset.range_mono (by omega)
  refine (Finset.sum_subset b ?_).symm.trans (Finset.sum_congr rfl ?_)
  · intro j hj hn
    simp only [Finset.mem_range] at hj hn
    have h := C.cell_shift_com loc a (-j : ℤ) (out_after (by omega) (by omega))
    rw [flag, mul_assoc, mul_assoc, ← mul_assoc (1-C.e a), C.a_vanish a h, mul_zero]
  · exact fun j hj => C.cell_hit loc g _ (Finset.mem_range.mp hj)

def mover (a : ℤ) (n : ℕ) (x : A) :=
  ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range j, T.t (-((k:ℤ)+1)) (C.mark a j * x)

theorem regroup (a : ℤ) (n : ℕ) (x : A) :
    C.mover a n x = ∑ k ∈ Finset.range n,
      T.t (-((k:ℤ)+1)) ((C.V a (k+1) - C.V a n)*x) := by
  induction n with
  | zero => simp [mover]
  | succ n ih =>
    rw [mover, Finset.sum_range_succ, ← mover, ih, Finset.sum_range_succ _ n,
      sub_self, zero_mul, map_zero, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← map_add, ← add_mul, mark, mul_sub, mul_one, ← C.VS]
    congr 2
    abel

theorem mover_bound (a : ℤ) (n : ℕ) (x : A) :
    ‖C.mover a n x‖ ≤ (n:ℝ)*‖x‖ := by
  rw [C.regroup]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _k ∈ Finset.range n, ‖x‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have e := Finset.mem_range.mp hk
      rw [Shift.norm_t]
      exact pn_mul (flip_sup (C.vP ..) (C.vP ..) (C.v_le le_rfl (by omega))) _
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem mover_zero (a : ℤ) (n : ℕ) (x : A) : C.vac * C.mover a n x = 0 := by
  rw [mover, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [← C.svac (-((k:ℤ)+1)), ← map_mul, ← mul_assoc, C.vac_mark, zero_mul, map_zero]

theorem move_eq {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (g : 2*n ≤ N) :
    (x+(C.mover a n x-T.t 1 (C.mover a n x))) * C.vac =
      C.V a n * x * C.vac + C.flag a n * T.S x * C.vac := by
  rw [C.all_hits loc g, mover, map_sum, ← Finset.sum_sub_distrib]
  simp only [shifted_sum]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, C.mark_sum, sub_mul, one_mul,
    add_mul, sub_mul, Finset.sum_mul, sub_mul]
  abel

end Cells

namespace Frame

variable [NeZero N] [PartialOrder A] [StarOrderedRing A] {u : ℤ → A} {C : Cells T}

theorem vac_id (F : Frame C u) (x : A) :
    C.vac*T.S x*C.vac = (N:ℝ) • (C.vac*x*C.vac) := by
  obtain ⟨z,hz⟩ := F.single x
  rw [Shift.S, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ _i ∈ Finset.range N, C.vac*x*C.vac := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = T.t j (C.vac*x*C.vac) := by rw [map_mul,map_mul,Cells.svac]
        _ = _ := by rw [hz, map_smul, Cells.svac]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

theorem local_to_global (_F : Frame C u) {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x) :
    C.V a n * x * C.vac = C.vac*x*C.vac := by
  suffices C.vac * (C.V a n * x * C.vac) = C.V a n * x * C.vac by
    rw [← this, ← mul_assoc, ← mul_assoc, pmL C.vP_all (C.vP ..) (C.vac_le ..)]
  have e (i : ℤ) : C.e i * (C.V a n * x * C.vac) = C.V a n * x * C.vac := by
    rw [← mul_assoc, ← mul_assoc]
    by_cases h : inside N a n i
    · rw [(C.comV ..).eq.symm, C.absorb_mod h]
    rw [(C.comV ..).eq.symm, mul_assoc _ (C.e i) x, (loc i h).eq, mul_assoc, mul_assoc, C.a_vac, mul_assoc]
  have b (m : ℕ) : C.V 0 m * (C.V a n * x * C.vac) = C.V a n * x * C.vac := by
    induction m with
    | zero => rw [Cells.V0, one_mul]
    | succ m ih => rw [Cells.VS,mul_assoc,e,ih]
  exact b N

end Frame

namespace Cells

variable [NeZero N] [PartialOrder A] [StarOrderedRing A] (C : Cells T)

/-- This seminorm does not pay for the volume of the whole ring. -/
def detect (i : ℤ) (x : A) := (1-C.e i)*T.S x*C.vac

theorem detect_add (i : ℤ) (x y : A) :
    C.detect i (x+y) = C.detect i x + C.detect i y := by
  simp only [detect, Shift.S_add, mul_add, add_mul]

theorem detect_at (i j : ℤ) (x : A) : ‖C.detect i x‖ = ‖C.detect j x‖ := by
  rw [← T.norm_t (j-i) (C.detect i x),detect,detect,map_mul,map_mul,map_sub,map_one,
    T.t_S,C.shift,sub_add_cancel,Cells.svac]

theorem detect_global (i : ℤ) (x : A) : ‖C.detect i x‖ ≤ (N:ℝ)*‖x‖ :=
  (mul_pn _ C.vP_all).trans ((pn_mul (C.proj i).one_sub _).trans (T.S_norm x))

theorem detect_local {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (b : ℤ) : ‖C.detect b x‖ ≤ (n:ℝ)*‖x‖ := by
  rcases le_total N n with g|g
  · exact (C.detect_global b x).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast g) (norm_nonneg _))
  rw [C.detect_at b a, detect, Shift.S_reverse, Finset.mul_sum, Finset.sum_mul]
  have sub : Finset.range n ⊆ Finset.range N := Finset.range_mono g
  rw [← Finset.sum_subset sub]
  · apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range n, ‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact (mul_pn _ C.vP_all).trans ((pn_mul (C.proj _).one_sub _).trans_eq (T.norm_t ..))
      _ = _ := by simp
  · intro j hj hn
    simp only [Finset.mem_range] at hj hn
    exact C.a_vanish _ (C.cell_shift_com loc a (-j : ℤ) (out_after (by omega) (by omega)))

end Cells

namespace Frame

variable [NeZero N] [PartialOrder A] [StarOrderedRing A] {u : ℤ → A} {C : Cells T}

theorem anchor_bound (F : Frame C u) {a : ℤ} {n : ℕ} {x y : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (g : 2*n ≤ N) (k : T.S y * C.vac = 0) :
    ‖(x+(C.mover a n x-T.t 1 (C.mover a n x))) * C.vac‖ ≤
      ‖x-y‖ + ‖C.detect 0 (x-y)‖ := by
  rw [C.move_eq loc g, F.local_to_global loc]
  apply (norm_add_le ..).trans
  apply add_le_add
  · have e : C.vac * y * C.vac = 0 := by
      have f := F.vac_id y
      rw [mul_assoc,k,mul_zero] at f
      exact (smul_eq_zero.mp f.symm).resolve_left (by exact_mod_cast (NeZero.ne N))
    have he : C.vac*x*C.vac = C.vac*(x-y)*C.vac := by
      rw [mul_sub,sub_mul,e,sub_zero]
    rw [he]
    exact (mul_pn _ C.vP_all).trans (pn_mul C.vP_all _)
  · rw [C.detect_at 0 a,Cells.detect, T.S_sub, mul_assoc, mul_assoc, sub_mul (T.S x),k,sub_zero]
    exact C.flag_norm a n _

end Frame

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Periodic reference gap from two complementary arcs -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

namespace Cells
variable (C : Cells T)

theorem mark_compare (a : ℤ) {i j : ℕ} (h : i ≤ j) :
    T.S (C.mark a j) ≤ T.S (C.mark a i) := by
  rw [← T.S_t ((i:ℤ) - j) (C.mark a j)]
  apply T.S_mono
  rw [mark, map_mul, shiftV, map_sub, map_one, shift,
      show (i:ℤ)-j+(a+j)=a+i by omega, mark]
  exact mul_ord' (C.proj _).one_sub (negR (C.comV ..)) (negR (C.comV ..))
    (C.v_le (by omega) (by omega))

theorem mark_count (a : ℤ) (j : ℕ) :
    ((j+1:ℕ):ℝ) • T.S (C.mark a j) ≤ (N:ℝ) • (1:A) := by
  have l := Finset.sum_le_sum (s := Finset.range (j+1)) (fun i hi =>
    C.mark_compare a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have eq : ∑ i ∈ Finset.range (j+1), T.S (C.mark a i) = T.S (1 - C.V a (j+1)) := by
    rw [← C.mark_sum]
    simp only [Shift.S, map_sum]
    rw [Finset.sum_comm]
  rw [Finset.sum_const, Finset.card_range, eq] at l
  rw [Nat.cast_smul_eq_nsmul, ← T.S_one]
  exact l.trans (T.S_mono (sub_le_self _ (C.vP ..).nonneg))

theorem mark_total (a : ℤ) (j : ℕ) (h : N ≤ 3*(j+1)) :
    T.S (C.mark a j) ≤ (3:ℝ) • (1:A) := by
  apply (smul_le_smul_iff_of_pos_left (show 0 < ((j+1:ℕ):ℝ) by positivity)).mp
  rw [smul_smul]
  exact (C.mark_count a j).trans (smul_le_smul_of_nonneg_right (by
    rw [mul_comm]
    exact_mod_cast h) zero_le_one)

theorem two_arcs [NeZero N] (m n : ℕ) (e : m+1+(n+1)=N)
    (hl : N ≤ 3*(m+1)) (hr : N ≤ 3*(n+1)) :
    T.S (C.V 0 m * C.V ↑(m+1) n) ≤ (N:ℝ) • C.vac + (6:ℝ) • (1:A) := by
  let i : ℤ := ↑(m+1)
  have h1 := ord_self (C.vP i n) ((C.comVV ..).mul_right (negR (C.comV ..)))
    (C.markP 0 m).nonneg
  have h2 := ord_self (C.vP 0 (m+1)) ((C.comVV ..).mul_right (negR (C.comV ..)))
    (C.markP i n).nonneg
  have he : C.V 0 (m+1) * C.V i (n+1) = C.vac := by
    simpa only [zero_add, i] using ((C.Vadd 0 (m+1) (n+1)).symm.trans (C.v_full _ e.ge))
  have hc : C.V 0 m * C.V i n ≤ C.vac + (C.mark 0 m + C.mark i n) := by
    apply le_trans _ (add_le_add le_rfl (add_le_add h1 h2))
    apply le_of_eq
    rw [← he, C.VS 0 m, C.VS i n, mul_sub (C.V 0 m), mul_one,
      mul_sub (C.V i n), (C.comVV i n 0 m).eq]
    rw [show C.V 0 m * C.e (0+↑m) = C.V 0 (m+1) by rfl, (C.comVV i n 0 (m+1)).eq]
    noncomm_ring
  apply (T.S_mono hc).trans
  rw [T.S_add,T.S_add,T.S_fixed C.svac]
  exact add_le_add le_rfl ((add_le_add (C.mark_total _ _ hl) (C.mark_total _ _ hr)).trans_eq
    (by module))

end Cells

theorem across {X Y P Q : A} (hX : IsStarProjection X) (hY : IsStarProjection Y)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hXY : Commute X Y)
    (hXQ : Commute X Q) (hYP : Commute Y P) (hPQ : Commute P Q)
    (hXP : ‖X*P‖ ≤ (1/2:ℝ)^11) (hYQ : ‖Y*Q‖ ≤ (1/2:ℝ)^11) :
    (997/1000:ℝ) • (1:A) - (X*Y + P*Q) ≤ (1-X)*(1-Q)+(1-Y)*(1-P) := by
  let d : ℝ := 2*(1/2:ℝ)^11
  have hx := leR (hX.isSelfAdjoint.add hP.isSelfAdjoint) (ppbound hX hP hXP)
  have hy := leR (hY.isSelfAdjoint.add hQ.isSelfAdjoint) (ppbound hY hQ hYQ)
  have hc : Commute ((1+d) • (1:A) - (X+P)) ((1+d) • (1:A) - (Y+Q)) :=
    ((Commute.one_left _).smul_left _).sub_left (((Commute.one_right _).smul_right _).sub_right
      ((hXY.add_right hXQ).add_left (hYP.symm.add_right hPQ)))
  have z := hc.mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have e : 0 ≤ d • ((X+P)+(Y+Q)) :=
    smul_nonneg (by unfold d; positivity) (add_nonneg
      (add_nonneg hX.nonneg hP.nonneg) (add_nonneg hY.nonneg hQ.nonneg))
  have v : 0 ≤ (2-(1+d)*(1+d)-997/1000) • (1:A) :=
    smul_nonneg (by unfold d; norm_num) zero_le_one
  apply sub_nonneg.mp
  apply (add_nonneg (add_nonneg z e) v).trans_eq
  simp only [sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hYP.eq]
  module

namespace Pair
variable (C : Pair T) [NeZero N]

theorem arc (a : ℤ) {k n : ℕ} (h : k+n<N) (hn : 1 ≤ n) (hN : 2 < N) :
    Commute (C.p.V a k) (C.q.V (a+k) n) ∧
    T.S ((1-C.p.V a k)*(1-C.q.V (a+k) n)) ≤ (29*N:ℝ) • T.S (C.h0 0) := by
  refine ⟨C.p.Vcom (fun i hi hk => C.ep_com _ (by omega) (by omega)), ?_⟩
  have b : C.PinnedBound (N-1) (1/29) := by
    intro i j hj hj'
    exact (smul_le_smul_of_nonneg_right (by norm_num : (1/29:ℝ) ≤ 23/660)
      (C.q.vP ..).one_sub.nonneg).trans (C.directed_gap i j hj (by omega))
  have z := C.zone a (k:=k) (n:=n) (by omega) hn h (by norm_num) b
  apply le_of_smul_le_smul_left _ (by norm_num : (0:ℝ)<1/29)
  rw [← T.S_real,smul_smul,show (1/29:ℝ)*(29*N)=N by ring,← C.sum_H a N]
  exact T.S_mono (z.trans (C.H_le hN _ (by omega)))

theorem arc_total (hN : 512 < N) (m n : ℕ) (e : m+1+(n+1)=N)
    (hl : N ≤ 3*(m+1)) (hr : N ≤ 3*(n+1)) :
    ((997/1000:ℝ)*N-6) • (1:A) - (N:ℝ) • C.groundP ≤ (58*N:ℝ) • T.S (C.h0 0) := by
  let i : ℤ := ↑(m+1)
  have a := C.arc (k:=m+1) (n:=n) 0 (by omega) (by omega) (by omega)
  have b := C.arc (k:=n+1) (n:=m) i (by omega) (by omega) (by omega)
  have v : C.q.V (N:ℤ) m = C.q.V 0 m := by
    simpa only [C.q.shiftV,add_zero] using (T.tn (C.q.V 0 m))
  rw [zero_add] at a
  rw [show i+↑(n+1:ℕ)=N by omega,v] at b
  have c := across (C.p.vP 0 (m+1)) (C.p.vP i (n+1)) (C.q.vP 0 m) (C.q.vP i n)
    (C.p.comVV ..) a.1 b.1 (C.q.comVV ..)
    (C.p_q (i:=0) (by omega) (by omega) (by omega) (by omega) (by omega))
    (C.p_q (i:=i) (by omega) (by omega) (by omega) (by omega) (by omega))
  have u : C.p.V 0 (m+1) * C.p.V i (n+1) = C.p.vac := by
    simpa only [zero_add, i] using ((C.p.Vadd 0 (m+1) (n+1)).symm.trans (C.p.v_full _ e.ge))
  rw [u] at c
  have r := T.S_mono c
  rw [T.S_sub,T.S_real,T.S_one,T.S_add,T.S_fixed C.p.svac,T.S_add] at r
  apply le_trans _ (r.trans ((add_le_add a.2 b.2).trans_eq (by module)))
  have s := sub_le_sub_left (add_le_add (le_refl ((N:ℝ) • C.p.vac)) (C.q.two_arcs m n e hl hr))
    ((997/1000:ℝ) • (N:ℝ) • (1:A))
  apply le_trans _ s
  exact le_of_eq (by rw [groundP]; module)

/-- The two arcs cover the periodic chain, leaving two omitted bond tests.
Averaging the cuts costs at most six identities before dividing by the length. -/
theorem ring_gap (hN : 512 < N) (h : T.S (C.h0 0) * C.groundP = 0) :
    (1/60:ℝ) • (1-C.groundP) ≤ T.S (C.h0 0) := by
  let E := 1-C.groundP
  let K := T.S (C.h0 0)
  have he : IsStarProjection E := C.gp.one_sub
  have hk : IsSelfAdjoint K :=
    (show 0 ≤ K from (T.S_zero.symm.le.trans (T.S_mono (C.h0_pos (by omega) _)))).isSelfAdjoint
  have r := C.arc_total hN (N/2-1) (N-N/2-1) (by omega) (by omega) (by omega)
  have g := star_left_conjugate_le_conjugate r E
  have z : E * C.groundP = 0 := by rw [show E=1-C.groundP by rfl,sub_mul,one_mul,pm C.gp,sub_self]
  have right : K * E = K := by rw [show E=1-C.groundP by rfl,mul_sub,mul_one,
    show K*C.groundP=0 from h,sub_zero]
  have left : E * K = K := by simpa only [star_mul,hk.star_eq,ps he] using congrArg star right
  change star E * _ * E ≤ star E * ((58*N:ℝ) • K) * E at g
  rw [ps he,mul_sub E,mul_smul_comm,mul_smul_comm,mul_one,z,smul_zero,sub_zero,smul_mul_assoc,
    pm he,mul_smul_comm,left,smul_mul_assoc,right] at g
  apply le_of_smul_le_smul_left _ (by positivity : (0:ℝ)<58*N)
  rw [smul_smul]
  apply le_trans _ g
  have hn : (512:ℝ) < N := by exact_mod_cast hN
  exact smul_le_smul_of_nonneg_right (by linarith) he.nonneg

end Pair

end
end Theory.KitaevStrict
