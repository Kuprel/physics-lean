import math.KitaevLocality

/-!
# Propagation estimates and the moving boundary

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Within`, `Interaction`, `EndTerms`, `Front`, `Boundary`, `Propagation`, `PhysicalTime`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval



/-! ### Spatial support on oriented intervals of a periodic chain -/

namespace JW
variable {N : ℕ} [NeZero N] {x y : Register N} {a b c d : ℤ}

def Within (a b : ℤ) (x : Register N) : Prop :=
  ∀ i g, Site N i g → (∀ j : ℤ, a ≤ j → j < b → ¬Int.ModEq N i j) → Commute g x

theorem Within.mono (hx : Within a b x) (l : c ≤ a) (r : b ≤ d) : Within c d x :=
  fun i g h e => hx i g h (fun j u v => e j (l.trans u) (v.trans_le r))

theorem Within.add (hx : Within a b x) (hy : Within a b y) : Within a b (x+y) :=
  fun i g h e => (hx i g h e).add_right (hy i g h e)

theorem Within.mul (hx : Within a b x) (hy : Within a b y) : Within a b (x*y) :=
  fun i g h e => (hx i g h e).mul_right (hy i g h e)

theorem Within.real (hx : Within a b x) (z : ℝ) : Within a b (z • x) :=
  fun i g h e => (hx i g h e).smul_right _

theorem Within.one : Within a b (1 : Register N) := fun _ _ _ _ => Commute.one_right _

theorem Within.flow (hx : Within a b x) (hy : Within a b y) (h : IsSelfAdjoint x) (t : ℝ) :
    Within a b (evolve x t y) := fun i g v e => evolve_comm h (hx i g v e) (hy i g v e) t

theorem Within.right (hy : Within c d y) (e : EvenOp y) (hx : Within a b x)
    (h : b ≤ c) (u : d ≤ a+N) : Commute y x := by
  apply commute_of_even e
  intro i g hg
  by_cases k : ∀ j : ℤ, c ≤ j → j < d → ¬Int.ModEq N i j
  · exact Or.inl (hy i g hg k)
  push Not at k
  obtain ⟨j,hj,hk,he⟩ := k
  exact Or.inr (hx i g hg fun l hl ht v => mod_ne (by omega : l < j) (by omega) (v.symm.trans he))

theorem Within.left (hy : Within c d y) (e : EvenOp y) (hx : Within a b x)
    (h : d ≤ a) (u : b ≤ c+N) : Commute y x := by
  apply commute_of_even e
  intro i g hg
  by_cases k : ∀ j : ℤ, c ≤ j → j < d → ¬Int.ModEq N i j
  · exact Or.inl (hy i g hg k)
  push Not at k
  obtain ⟨j,hj,hk,he⟩ := k
  exact Or.inr (hx i g hg fun l hl ht v => mod_ne (by omega : j < l) (by omega) (he.symm.trans v))

theorem Within.off {m : ℕ} (hx : Within a b x) (l : -(m:ℤ) ≤ a) (r : b ≤ m+1) :
    Off 0 m x := by
  intro i g h e
  rw [zero_sub,rd_neg] at e
  exact hx i g h fun j u v k => (not_le_of_gt e) ((rd_le k).trans (by omega))

theorem Off.base (hx : Off 0 2 x) : Within (-2) 3 x := by
  intro i g h e
  apply hx i g h
  rw [zero_sub,rd_neg]
  obtain ⟨j,hj,v⟩ := rd_repr N i
  by_contra! k
  exact e j (by omega) (by omega) hj

def piece (F : ℤ → Register N) (a b : ℤ) :=
  ∑ i ∈ Finset.range (b-a).toNat, F (a+i)

theorem piece_split {a b c : ℤ} (F : ℤ → Register N) (h : a ≤ b) (k : b ≤ c) :
    piece F a c = piece F a b + piece F b c := by
  unfold piece
  rw [show (c-a).toNat=(b-a).toNat+(c-b).toNat by omega,Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg F (by omega)

theorem piece_one {a b : ℤ} (F : ℤ → Register N) (h : b=a+1) : piece F a b = F a := by
  rw [piece,show (b-a).toNat=1 by omega]
  simp

theorem piece_self (F : ℤ → Register N) (hf : ∀ i, IsSelfAdjoint (F i)) (a b : ℤ) :
    IsSelfAdjoint (piece F a b) := by
  rw [isSelfAdjoint_iff,piece,star_sum]
  exact Finset.sum_congr rfl fun _ _ => (hf _).star_eq

theorem piece_within {F : ℤ → Register N} {r : ℤ} (hf : ∀ i, Within i (i+r) (F i))
    (l : c ≤ a) (u : b+r-1 ≤ d) : Within c d (piece F a b) := by
  intro i g h e
  apply Commute.sum_right
  intro j hj
  have := Finset.mem_range.mp hj
  exact ((hf _).mono (by omega : c ≤ a+j) (by omega : a+(j:ℤ)+r ≤ d)) i g h e

theorem piece_even {F : ℤ → Register N} (hf : ∀ i, EvenOp (F i)) (a b : ℤ) :
    EvenOp (piece F a b) := Commute.sum_right _ _ _ fun _ _ => hf _

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {a b : ℤ}

/-! ### Decomposition by interaction length -/

def onsite (N : ℕ) [NeZero N] (s : ℝ) (i : ℤ) :=
  (1/4+s/2+s^2/2) • (1:Register N) - (1/4+s/2) • Z N i

def bond (N : ℕ) [NeZero N] (s : ℝ) (i : ℤ) :=
  (-(1/4+s/2)) • X N i

def triple (N : ℕ) [NeZero N] (i : ℤ) :=
  (1/4:ℝ) • (Z N i * X N (i+1))

def restricted (N : ℕ) [NeZero N] (s : ℝ) (a b : ℤ) :=
  piece (onsite N s) a b + piece (bond N s) a (b-1) + piece (triple N) a (b-2)

theorem z_here (i : ℤ) : Within i (i+1) (Z N i) := by
  intro j g h e
  rcases h with rfl|rfl
  · exact B_test (e _ (by omega) (by omega)) _
  · exact C_test (e _ (by omega) (by omega)) _ _

theorem x_here (i : ℤ) : Within i (i+2) (X N i) := by
  intro j g h e
  rcases h with rfl|rfl
  · exact B_test (e _ (by omega) (by omega)) _
  · exact C_test (e _ (by omega) (by omega)) _ _

theorem site_here (i : ℤ) : Within i (i+1) (onsite N s i) := by
  intro j g h e
  exact ((Commute.one_right _).smul_right _).sub_right (((z_here i) j g h e).smul_right _)

theorem bond_here (i : ℤ) : Within i (i+2) (bond N s i) := (x_here _).real _

theorem triple_here (i : ℤ) : Within i (i+3) (triple N i) :=
  (((z_here _).mono le_rfl (by omega)).mul ((x_here _).mono (by omega) (by omega))).real _

theorem restricted_here : Within a b (restricted N s a b) :=
  ((piece_within site_here le_rfl (by omega)).add
    (piece_within bond_here le_rfl (by omega))).add (piece_within triple_here le_rfl (by omega))

theorem x_even (i : ℤ) : EvenOp (X N i) := by
  have e := (show EvenOp (X N 1) from PiX).shift (i-1)
  rwa [tX,sub_add_cancel] at e

theorem site_even (i : ℤ) : EvenOp (onsite N s i) :=
  ((Commute.one_right _).smul_right _).sub_right ((PiZ i).smul_right _)

theorem bond_even (i : ℤ) : EvenOp (bond N s i) :=
  (show Commute _ _ from x_even i).smul_right _

theorem triple_even (i : ℤ) : EvenOp (triple N i) :=
  ((PiZ i).mul_right (x_even _)).smul_right _

theorem restricted_sa (hN : 2 < N) : IsSelfAdjoint (restricted N s a b) := by
  have z (i : ℤ) : IsSelfAdjoint (onsite N s i) := by
    simp only [isSelfAdjoint_iff,onsite,star_smul,star_trivial,star_sub,star_one,Zs]
  have y (i : ℤ) : IsSelfAdjoint (bond N s i) := by
    simp only [isSelfAdjoint_iff,bond,star_smul,star_trivial,Xs]
  have v (i : ℤ) : IsSelfAdjoint (triple N i) := by
    have c : Commute (Z N i) (X N (i+1)) :=
      ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
    rw [isSelfAdjoint_iff,triple,star_smul,star_trivial,star_mul,Xs,Zs,c.eq]
  exact ((piece_self _ z _ _).add (piece_self _ y _ _)).add (piece_self _ v _ _)

theorem z_unit (i : ℤ) : ‖Z N i‖ ≤ 1 := by
  have z : ‖star (Z N i)*Z N i‖ = ‖Z N i‖ * ‖Z N i‖ := CStarRing.norm_star_mul_self
  rw [Zs,Zsq,norm_one] at z
  nlinarith

theorem x_unit (i : ℤ) : ‖X N i‖ ≤ 1 := by
  have z : ‖star (X N i)*X N i‖ = ‖X N i‖ * ‖X N i‖ := CStarRing.norm_star_mul_self
  rw [Xs,Xsq,norm_one] at z
  nlinarith

theorem bond_small (hs : s ∈ Icc 0 (1/96)) (i : ℤ) : ‖bond N s i‖ ≤ 13/50 := by
  rw [bond,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (by linarith [hs.1])]
  exact (mul_le_of_le_one_right (by linarith [hs.1]) (x_unit _)).trans (by linarith [hs.2])

theorem triple_small (i : ℤ) : ‖triple N i‖ ≤ 1/4 := by
  rw [triple,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) ((normL (z_unit _) _).trans (x_unit _))

theorem site_t (i j : ℤ) : (shift N).t i (onsite N s j) = onsite N s (i+j) := by
  simp [onsite]

theorem bond_t (i j : ℤ) : (shift N).t i (bond N s j) = bond N s (i+j) := by
  simp [bond]

theorem triple_t (i j : ℤ) : (shift N).t i (triple N j) = triple N (i+j) := by
  simp [triple,add_assoc]

theorem local_split : h N s = onsite N s 0 + bond N s 1 + triple N 0 := by
  have r : (p N).e 0 = (1/2:ℝ) • (1+Z N 0) := rfl
  have u : (q N).e 1 = (1/2:ℝ) • (1+X N 1) := rfl
  rw [h,r,u,onsite,bond,triple,zero_add]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_add,add_mul,one_mul,mul_one]
  module

theorem piece_total {F : ℤ → Register N} (h : ∀ i j, (shift N).t i (F j) = F (i+j))
    (i a : ℤ) : (shift N).S (F i) = piece F a (a+N) := by
  have e : (shift N).S (F i) = (shift N).S (F a) := by
    rw [← Shift.S_t _ (a-i) (F i), h,sub_add_cancel]
  rw [e,piece,show (a+(N:ℤ)-a).toNat=N by omega,Shift.S]
  exact Finset.sum_congr rfl fun j _ => (h _ _).trans (congrArg F (add_comm _ _))

theorem full_split (a : ℤ) :
    H N s = piece (onsite N s) a (a+N) + piece (bond N s) a (a+N) +
      piece (triple N) a (a+N) := by
  rw [H,local_split,Shift.S_add,Shift.S_add,piece_total site_t _ a,
    piece_total bond_t _ a,piece_total triple_t _ a]

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {a b : ℤ}

variable {x y z : Register N} {D : ℝ}

/-! ### Only the three interaction terms at a cut contribute to transport -/

theorem extend_right_one (lo : a+2 ≤ b) :
    restricted N s a (b+1)-restricted N s a b =
      onsite N s b + bond N s (b-1) + triple N (b-2) := by
  rw [restricted,restricted,piece_split _ (b:=b) (by omega) (by omega),
    piece_split (bond N s) (b:=b-1) (by omega) (by omega),
    piece_split (triple N) (b:=b-2) (by omega) (by omega),
    piece_one _ (show b+1=b+1 from rfl),piece_one (bond N s) (show b+1-1=b-1+1 by omega),
    piece_one (triple N) (show b+1-2=b-2+1 by omega)]
  abel

theorem extend_left_one (lo : a+2 ≤ b) :
    restricted N s (a-1) b-restricted N s a b =
      onsite N s (a-1)+bond N s (a-1)+triple N (a-1) := by
  have sp (f : ℤ → Register N) {e : ℤ} (h : a ≤ e) :
      piece f (a-1) e = f (a-1)+piece f a e := by
    rw [piece_split _ (b:=a) (by omega) h,piece_one _ (show a=a-1+1 by omega)]
  rw [restricted,restricted,sp _ (by omega),sp _ (by omega),sp _ (by omega)]
  abel

theorem br_close (hx : Commute x z) :
    ‖br x y‖ ≤ 2*‖x‖*‖z-y‖ := by
  have h := br_norm x (z-y)
  rwa [br_sub,br_eq hx,zero_sub,norm_neg] at h

theorem flux {u v w B C E : Register N}
    (a : Commute B v) (b : Commute C w) (c : Commute E v)
    (p : ‖B‖ ≤ 13/50) (q : ‖C‖ ≤ 1/4) (r : ‖E‖ ≤ 1/4)
    (e : ‖y‖ ≤ ‖br B u‖ + ‖br C u‖ + ‖br E u‖) :
    ‖y‖ ≤ 51/50*‖v-u‖ + 1/2*‖w-u‖ := by
  apply e.trans
  linarith [br_close (y:=u) a,br_close (y:=u) b,br_close (y:=u) c,
    mul_le_mul_of_nonneg_right p (norm_nonneg (v-u)),mul_le_mul_of_nonneg_right q (norm_nonneg (w-u)),
    mul_le_mul_of_nonneg_right r (norm_nonneg (v-u))]

theorem right_flux (hs : s ∈ Icc 0 (1/96)) (lo : a+2 ≤ b) (hi : b+2 ≤ a+N)
    (u : Within a b x) (v : Within a (b-1) y) (w : Within a (b-2) z)
    {k : ℕ} (hk : k=1 ∨ k=2) :
    ‖br (restricted N s a (b+k)-restricted N s a b) x‖ ≤
      51/50*‖y-x‖ + 1/2*‖z-x‖ := by
  apply flux ((bond_here (s:=s) (b-1)).right (bond_even _) v le_rfl (by omega))
    ((triple_here (b-2)).right (triple_even _) w le_rfl (by omega))
    ((triple_here (b-1)).right (triple_even _) v le_rfl (by omega))
    (bond_small hs _) (triple_small _) (triple_small _)
  have a0 := (site_here (s:=s) b).right (site_even _) u le_rfl (by omega)
  have a1 := (site_here (s:=s) (b+1)).right (site_even _) u (by omega) (by omega)
  have a2 := (bond_here (s:=s) b).right (bond_even _) u le_rfl (by omega)
  have h : ‖br (restricted N s a (b+1)-restricted N s a b) x‖ ≤
      ‖br (bond N s (b-1)) x‖ + ‖br (triple N (b-2)) x‖ := by
    rw [extend_right_one lo,br_add',br_add',br_eq a0,zero_add]
    exact norm_add_le ..
  rcases hk with rfl|rfl
  · push_cast
    exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
  push_cast
  rw [show b+2=b+1+1 by omega,
    show restricted N s a (b+1+1)-restricted N s a b =
      (restricted N s a (b+1)-restricted N s a b) +
      (restricted N s a (b+1+1)-restricted N s a (b+1)) by abel,
    extend_right_one (by omega : a+2 ≤ b+1),br_add',br_add' (_+_),br_add',br_eq a1,
    show b+1-1=b by omega,br_eq a2,zero_add,zero_add,show b+1-2=b-1 by omega]
  exact (norm_add_le ..).trans (add_le_add h le_rfl)

theorem left_flux (hs : s ∈ Icc 0 (1/96)) (lo : a+2 ≤ b) (hi : b ≤ a-2+N)
    (u : Within a b x) (v : Within (a+1) b y) (w : Within (a+2) b z)
    {k : ℕ} (hk : k=1 ∨ k=2) :
    ‖br (restricted N s (a-k) b-restricted N s a b) x‖ ≤
      51/50*‖y-x‖ + 1/2*‖z-x‖ := by
  apply flux ((bond_here (s:=s) (a-1)).left (bond_even _) v (by omega) (by omega))
    ((triple_here (a-1)).left (triple_even _) w (by omega) (by omega))
    ((triple_here (a-2)).left (triple_even _) v (by omega) (by omega))
    (bond_small hs _) (triple_small _) (triple_small _)
  have a0 := (site_here (s:=s) (a-1)).left (site_even _) u (by omega) (by omega)
  have a1 := (site_here (s:=s) (a-2)).left (site_even _) u (by omega) (by omega)
  have a2 := (bond_here (s:=s) (a-2)).left (bond_even _) u (by omega) (by omega)
  have h : ‖br (restricted N s (a-1) b-restricted N s a b) x‖ ≤
      ‖br (bond N s (a-1)) x‖ + ‖br (triple N (a-1)) x‖ := by
    rw [extend_left_one lo,br_add',br_add',br_eq a0,zero_add]
    exact norm_add_le ..
  rcases hk with rfl|rfl
  · push_cast
    exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
  push_cast
  rw [show a-2=a-1-1 by omega,
    show restricted N s (a-1-1) b-restricted N s a b =
      (restricted N s (a-1) b-restricted N s a b) +
      (restricted N s (a-1-1) b-restricted N s (a-1) b) by abel,
    extend_left_one (by omega : a-1+2 ≤ b),br_add',br_add' (_+_),br_add',
    show a-1-1=a-2 by omega,br_eq a1,br_eq a2,zero_add,zero_add]
  exact (norm_add_le ..).trans (add_le_add h le_rfl)

theorem periodic_piece {F : ℤ → Register N} (hf : ∀ i j, (shift N).t i (F j) = F (i+j))
    (a b : ℤ) : piece F (a+N) (b+N) = piece F a b := by
  rw [piece,piece,show b+N-(a+N)=b-a by omega]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (a+N+(j:ℤ))=(N:ℤ)+(a+j) by omega,← hf,Shift.tn]

theorem exterior_piece {F : ℤ → Register N} {r : ℤ}
    (hf : ∀ i j, (shift N).t i (F j) = F (i+j))
    (hf' : ∀ i, Within i (i+r) (F i)) (ef : ∀ i, EvenOp (F i))
    (hr : 1 ≤ r) (hu : r ≤ 3) (lo : a+2 ≤ b) (hi : b+4 ≤ a+N) (u : Within a b x) :
    br (piece F a (a+N)) x =
      br (piece F a (b+2-(r-1))) x + br (piece F (a-2) (b-(r-1))) x -
      br (piece F a (b-(r-1))) x := by
  let l := b+2-(r-1)
  have m : Within b (a+N) (piece F l (a-2+N)) := piece_within hf' (by dsimp [l];omega) (by omega)
  have c := m.right (piece_even ef _ _) u le_rfl le_rfl
  rw [piece_split F (b:=l) (by dsimp [l];omega) (by dsimp [l];omega),
    piece_split F (a:=l) (b:=a-2+N) (by dsimp [l];omega) (by omega),
    periodic_piece hf, piece_split F (a:=a-2) (b:=a) (c:=b-(r-1)) (by omega) (by omega),
    br_add',br_add',br_eq c,zero_add,br_add' (piece F (a-2) a)]
  dsimp [l]
  abel

theorem boundary_pair (lo : a+2 ≤ b) (hi : b+4 ≤ a+N) (u : Within a b x) :
    br (H N s - restricted N s a b) x =
      br (restricted N s a (b+2) - restricted N s a b) x +
      br (restricted N s (a-2) b - restricted N s a b) x := by
  have t := exterior_piece (site_t (s:=s)) site_here site_even (by omega) (by omega) lo hi u
  have q := exterior_piece (bond_t (s:=s)) bond_here bond_even (by omega) (by omega) lo hi u
  have v := exterior_piece triple_t triple_here triple_even (by omega) (by omega) lo hi u
  norm_num only [sub_self,sub_zero,show (2:ℤ)-1=1 by norm_num,show (3:ℤ)-1=2 by norm_num] at t q v
  rw [full_split a]
  simp only [restricted,br_sub',br_add',t,q,v]
  abel

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


/-! ### A differential estimate for a moving boundary -/

section
variable {A : Type*} [CStarAlgebra A] {H K : A} {D : ℝ}

theorem drift_pos (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (x : A) {t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ D)
    (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ 41/10*(D*Real.exp (41/10*|u|))) :
    ‖evolve H t x - evolve K t x‖ ≤ D*Real.exp (41/10*t) := by
  let f (u : ℝ) := adj (wave K u) (evolve H u x)
  let d (u : ℝ) := adj (wave K u) (Complex.I • br (H-K) (evolve H u x))
  have a (u : ℝ) : HasDerivAt f (d u) u := by
    have z := (wave_path k).derivative (evolve_deriv h x u)
    rw [br_rev K (evolve H u x), ← smul_add, ← sub_eq_add_neg, ← br_sub'] at z
    exact z
  have b (u : ℝ) (hu : u ∈ Ico 0 t) : ‖d u‖ ≤ 41/10*(D*Real.exp (41/10*u)) := by
    dsimp only [d]
    rw [adj_norm (wave_unit k _),norm_smul,Complex.norm_I,one_mul,
      show H-K=-(K-H) by abel,show br (-(K-H)) (evolve H u x) = -br (K-H) (evolve H u x)
        by rw [br,br,neg_mul,mul_neg];abel,norm_neg]
    simpa only [abs_of_nonneg hu.1] using c u
  have df (u : ℝ) : HasDerivAt (fun u => D*Real.exp (41/10*u))
      (41/10*(D*Real.exp (41/10*u))) u := by
    convert ((((hasDerivAt_id' u).const_mul (41/10:ℝ))).exp).const_mul D using 1 <;>
      first | rfl | ring
  have dd (u : ℝ) : HasDerivAt (fun u => f u - f 0) (d u) u := (a u).sub_const _
  have z := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun u => f u - f 0) (f' := d)
    (B := fun u => D*Real.exp (41/10*u)) (B' := fun u => 41/10*(D*Real.exp (41/10*u)))
    (fun u _ => (dd u).continuousAt.continuousWithinAt)
    (fun u _ => (dd u).hasDerivWithinAt) (by simpa using hd)
    df b (right_mem_Icc.mpr ht)
  dsimp only [f] at z
  rw [wave_zero,evolve_zero,adj_id] at z
  rw [← adj_norm (wave_unit k t),adj_sub,show evolve K t x = adj (star (wave K t)) x from rfl,
    adj_cancel (wave_unit k t)]
  exact z


theorem drift (h : IsSelfAdjoint H) (k : IsSelfAdjoint K) (x : A)
    (hd : 0 ≤ D)
    (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ 41/10*(D*Real.exp (41/10*|u|))) (t : ℝ) :
    ‖evolve H t x - evolve K t x‖ ≤ D*Real.exp (41/10*|t|) := by
  rcases le_total 0 t with a|a
  · rw [abs_of_nonneg a]; exact drift_pos h k x a hd c
  have w (H : A) (v : ℝ) : evolve (-H) v x = evolve H (-v) x := by simp [evolve,wave]
  have e (u : ℝ) : ‖br ((-K)-(-H)) (evolve (-H) u x)‖ ≤ 41/10*(D*Real.exp (41/10*|u|)) := by
    have y := c (-u)
    rw [w,show -K- -H= -(K-H) by abel,
      show br (-(K-H)) (evolve H (-u) x) = -br (K-H) (evolve H (-u) x)
        by rw [br,br,neg_mul,mul_neg];abel,norm_neg]
    rwa [abs_neg] at y
  have v := drift_pos h.neg k.neg x (neg_nonneg.mpr a) hd e
  rw [w,w,neg_neg] at v
  rwa [abs_of_nonpos a]

/-- Consecutive truncations of an interval can differ by one or two sites. -/
def Jump (x : A) (K : ℕ → A) (d k : ℕ) (t : ℝ) :=
  ‖evolve (K d) t x - evolve (K (d+k)) t x‖

def CostAt (D : ℝ) (d : ℕ) : ℝ := 4*D/2^d

theorem path_bound {K : ℕ → A} {x : A} {M : ℕ} (hx : ‖x‖ ≤ D)
    (sa : ∀ d, IsSelfAdjoint (K d))
    (v : ∀ d, d+2 ≤ M → ∀ k, (k=1 ∨ k=2) → ∀ t,
      ‖br (K (d+2+k)-K (d+2)) (evolve (K (d+2)) t x)‖ ≤
      51/50*Jump x K (d+1) 1 t + 1/2*Jump x K d 2 t)
    {d k : ℕ} (hd : d ≤ M) (hk : k=1 ∨ k=2) (t : ℝ) :
    Jump x K d k t ≤ CostAt D d * Real.exp (41/10*|t|) := by
  have nn := (norm_nonneg x).trans hx
  induction d using Nat.strong_induction_on generalizing k t
  rename_i d ih
  rcases d with _|_|d
  · have b := norm_sub_le (evolve (K 0) t x) (evolve (K (0+k)) t x)
    rw [evolve_norm (sa _),evolve_norm (sa _)] at b
    apply b.trans
    apply le_trans _ (le_mul_of_one_le_right (by unfold CostAt; positivity)
      (Real.one_le_exp_iff.mpr (by positivity)))
    unfold CostAt
    norm_num
    linarith
  · have b := norm_sub_le (evolve (K 1) t x) (evolve (K (1+k)) t x)
    rw [evolve_norm (sa _),evolve_norm (sa _)] at b
    apply b.trans
    apply le_trans _ (le_mul_of_one_le_right (by unfold CostAt; positivity)
      (Real.one_le_exp_iff.mpr (by positivity)))
    unfold CostAt
    norm_num
    linarith
  apply drift (sa _) (sa _) x (by unfold CostAt;positivity) _ t
  intro u
  have r := ih (d+1) (by omega) (show d+1 ≤ M by omega) (Or.inl rfl) u
  have l := ih d (by omega) (show d ≤ M by omega) (Or.inr rfl) u
  apply (v d hd k hk u).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left r (by norm_num))
    (mul_le_mul_of_nonneg_left l (by norm_num))).trans
  have f : CostAt D (d+1) = 2 * CostAt D (d+2) := by
    rw [CostAt,CostAt,pow_succ _ (d+1)];ring
  have g : CostAt D d = 4 * CostAt D (d+2) := by
    rw [CostAt,CostAt,pow_add];ring
  rw [f,g]
  change _ ≤ 41/10*(CostAt D (d+2)*_)
  linarith [show 0 ≤ CostAt D (d+2)*Real.exp (41/10*|u|) by unfold CostAt;positivity]

end

section
variable {A : Type*} [CStarAlgebra A] {D : ℝ}

theorem flux_bound {K : ℕ → A} {x : A} {m : ℕ} (hx : ‖x‖ ≤ D)
    (sa : ∀ d, IsSelfAdjoint (K d))
    (v : ∀ d, d+2 ≤ m+2 → ∀ k, (k=1 ∨ k=2) → ∀ t,
      ‖br (K (d+2+k)-K (d+2)) (evolve (K (d+2)) t x)‖ ≤
      51/50*Jump x K (d+1) 1 t + 1/2*Jump x K d 2 t)
    (t : ℝ) :
    ‖br (K (m+2+2)-K (m+2)) (evolve (K (m+2)) t x)‖ ≤
      41/10 * (D/2^m*Real.exp (41/10*|t|)) := by
  have r := path_bound hx sa v (show m+1 ≤ m+2 by omega) (Or.inl rfl) t
  have l := path_bound hx sa v (show m ≤ m+2 by omega) (Or.inr rfl) t
  apply (v m le_rfl 2 (Or.inr rfl) t).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left r (by norm_num))
    (mul_le_mul_of_nonneg_left l (by norm_num))).trans
  have f : CostAt D (m+1) = 2 * (D/2^m) := by rw [CostAt,pow_succ];ring
  have g : CostAt D m = 4 * (D/2^m) := by rw [CostAt];ring
  rw [f,g]
  have := (norm_nonneg _).trans hx
  linarith [show 0 ≤ (D/2^m)*Real.exp (41/10*|t|) by positivity]

end

namespace JW
variable {N : ℕ} [NeZero N] {s D : ℝ} {a b : ℤ} {x : Register N} {m : ℕ}

theorem right_travel (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hx : Off 0 2 x)
    (nx : ‖x‖ ≤ D) (lo : a ≤ -2) (hi : b+2 ≤ a+N) (hb : b=m+5) (t : ℝ) :
    ‖br (restricted N s a (b+2)-restricted N s a b) (evolve (restricted N s a b) t x)‖ ≤
      41/10 * (D/2^m*Real.exp (41/10*|t|)) := by
  let K (d : ℕ) := restricted N s a (3+d)
  have sa (d : ℕ) : IsSelfAdjoint (K d) := restricted_sa hN
  have l (d : ℕ) (u : ℝ) : Within a (3+d) (evolve (K d) u x) :=
    restricted_here.flow (hx.base.mono lo (by omega)) (sa d) u
  rw [show b+2=3+↑(m+2+2:ℕ) by omega,show b=3+↑(m+2:ℕ) by omega]
  apply flux_bound (K:=K) nx sa _ t
  intro d hd k hk u
  have z := right_flux hs (by omega : a+2 ≤ 3+↑(d+2:ℕ)) (by omega) (l (d+2) u)
    ((l (d+1) u).mono le_rfl (by omega)) ((l d u).mono le_rfl (by omega)) hk
  rw [show 3+↑(d+2:ℕ)+(k:ℤ)=3+↑(d+2+k:ℕ) by omega] at z
  exact z

theorem left_travel (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hx : Off 0 2 x)
    (nx : ‖x‖ ≤ D) (lo : 3 ≤ b) (hi : b ≤ a-2+N) (ha : a = -4-(m:ℤ)) (t : ℝ) :
    ‖br (restricted N s (a-2) b-restricted N s a b) (evolve (restricted N s a b) t x)‖ ≤
      41/10 * (D/2^m*Real.exp (41/10*|t|)) := by
  let K (d : ℕ) := restricted N s (-2-d) b
  have sa (d : ℕ) : IsSelfAdjoint (K d) := restricted_sa hN
  have l (d : ℕ) (u : ℝ) : Within (-2-d : ℤ) b (evolve (K d) u x) :=
    restricted_here.flow (hx.base.mono (by omega) lo) (sa d) u
  rw [show a-2= -2-↑(m+2+2:ℕ) by omega,show a= -2-↑(m+2:ℕ) by omega]
  apply flux_bound (K:=K) nx sa _ t
  intro d hd k hk u
  have z := left_flux hs (by omega : -2-↑(d+2:ℕ)+2 ≤ b) (by omega) (l (d+2) u)
    ((l (d+1) u).mono (by omega) le_rfl) ((l d u).mono (by omega) le_rfl) hk
  rw [show -2-↑(d+2:ℕ)-(k:ℤ)= -2-↑(d+2+k:ℕ) by omega] at z
  exact z

/-- Independent estimates at the two ends prevent the velocity from
doubling when the observable has a left and a right boundary. -/
theorem physical_light (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hx : Off 0 2 x)
    (nx : ‖x‖ ≤ D) (hm : 6 ≤ m) (t : ℝ) :
    tail m (evolve (H N s) t x) * 2^(m+1) ≤
      256*D*Real.exp (41/10*|t|) := by
  have hd := (norm_nonneg x).trans nx
  by_cases w : N ≤ 2*m+1
  · have h : Off 0 m (evolve (H N s) t x) := by
      intro i g hg hi
      rw [zero_sub,rd_neg] at hi
      obtain ⟨j,l,u,p⟩ := inside_full (N:=N) (a:=-(m:ℤ)) (i:=i)
      exact False.elim ((not_le_of_gt hi) ((rd_le p).trans (by omega)))
    have k := tail_le (x:=evolve (H N s) t x) h
    rw [sub_self,norm_zero] at k
    exact (mul_nonpos_of_nonpos_of_nonneg k (by positivity)).trans (by positivity)
  let d := m-6
  let a : ℤ := -4-d
  let b : ℤ := d+5
  let K := restricted N s a b
  have lo : a ≤ -2 := by dsimp [a]; omega
  have hi : 3 ≤ b := by dsimp [b]; omega
  have z : b+4 ≤ a+N := by dsimp [a,b,d];omega
  have y : Within a b x := hx.base.mono lo hi
  have g : IsSelfAdjoint K := restricted_sa hN
  have ok (u : ℝ) : Within a b (evolve K u x) := restricted_here.flow y g u
  have c (u : ℝ) : ‖br (H N s-K) (evolve K u x)‖ ≤
      41/10*(2*D/2^d*Real.exp (41/10*|u|)) := by
    rw [show K = restricted N s a b from rfl,boundary_pair (by omega) z (ok u)]
    apply (norm_add_le ..).trans
    apply (add_le_add (right_travel hN hs hx nx lo (by omega) (m:=d) rfl u)
      (left_travel hN hs hx nx hi (by omega) (m:=d) rfl u)).trans_eq
    ring
  have e := drift g (Hself hN s) x (by positivity : 0 ≤ 2*D/2^d) c t
  have r : Off 0 m (evolve K t x) := (ok t).off (by dsimp [a,d];omega) (by dsimp [b,d];omega)
  rw [norm_sub_rev] at e
  apply (mul_le_mul_of_nonneg_right ((tail_le r).trans e) (by positivity)).trans_eq
  rw [show m+1=d+7 by dsimp [d];omega,pow_add]
  field_simp
  ring

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Boundary estimates for an interaction crossing the edge of an interval -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

def Exterior (m : ℕ) (g : Register N) := ∀ y, Off 0 m y → Commute y g

theorem disjoint (hy : Off j n y) (ey : EvenOp y) (far : m+n < rd N j) :
    Exterior m y := by
  intro x hx
  symm
  apply commute_of_even ey
  intro i g hg
  rcases lt_or_ge n (rd N (j-i)) with e|e
  · exact Or.inl (hy _ _ hg e)
  exact Or.inr (hx _ _ hg (by rw [zero_sub,rd_neg];have := rd_tri N j i;omega))

theorem interior (hy : Off j n y) (h : rd N j+n ≤ m) :
    Off 0 m y := by
  intro i g hg hi
  rw [zero_sub,rd_neg] at hi
  have a := rd_tri N i j
  rw [rd_symm] at a
  exact hy _ _ hg (by omega)

namespace Weight
variable {W : Weight} {K L : Register N} {I J : ℝ}

/-- Remove an interior and an exterior Hamiltonian at every cut.  Only
the commutator with the remaining boundary interaction needs estimating. -/
def Rate (W : Weight) (K : Register N) (J : ℝ) : Prop :=
  ∀ (x : Register N) (D : ℝ), W.Has x D → ∀ m : ℕ,
    ∃ G H : Register N, IsSelfAdjoint G ∧ IsSelfAdjoint H ∧ Off 0 m G ∧ Exterior m H ∧
      ‖br (K-(G+H)) x‖ * W.w (m+1) ≤ J*D

theorem Rate.mono (h : W.Rate K I) (v : I ≤ J) : W.Rate K J := by
  intro x D hx m
  obtain ⟨G,H,a,b,c,d,r⟩ := h _ _ hx m
  exact ⟨G,H,a,b,c,d,r.trans (mul_le_mul_of_nonneg_right v ((norm_nonneg _).trans hx.1))⟩

theorem Rate.add (hk : W.Rate K I) (hl : W.Rate L J) :
    W.Rate (K+L) (I+J) := by
  intro x D hx m
  obtain ⟨G,H,a,b,c,d,r⟩ := hk _ _ hx m
  obtain ⟨A,B,e,f,g,h,s⟩ := hl _ _ hx m
  refine ⟨G+A,H+B,a.add e,b.add f,fun i t ht hi => (c i t ht hi).add_right (g i t ht hi),
    fun z hz => (d z hz).add_right (h z hz),?_⟩
  rw [show K+L-(G+A+(H+B))=(K-(G+H))+(L-(A+B)) by abel,br_add',add_mul]
  apply (mul_le_mul_of_nonneg_right (norm_add_le ..) (W.pos _).le).trans
  rw [add_mul]
  exact add_le_add r s

theorem Rate.neg (hk : W.Rate K I) : W.Rate (-K) I := by
  intro x D hx m
  obtain ⟨G,H,a,b,c,d,r⟩ := hk _ _ hx m
  refine ⟨-G,-H,a.neg,b.neg,fun i t ht hi => (c i t ht hi).neg_right,
    fun z hz => (d z hz).neg_right,?_⟩
  rw [show br (-K-(-G+ -H)) x = -br (K-(G+H)) x by unfold br; noncomm_ring,norm_neg]
  exact r

theorem br_shift (hx : W.Has x D) (hy : Off j n y) (ey : EvenOp y)
    (a : m < rd N j + n) :
    ‖br y x‖ * W.w (m+1) ≤ 2*‖y‖*W.w (n+n)*D := by
  have hd := (norm_nonneg _).trans hx.1
  rcases lt_or_ge m (n+n) with h|h
  · have z := W.pos (n+n)
    exact (mul_le_mul (br_norm ..) (W.mono h) (W.pos _).le (by positivity)).trans
      (by rw [mul_right_comm];gcongr;exact hx.1)
  let k := m-(n+n)
  have t := W.mul (k+1) (n+n)
  rw [show k+1+(n+n)=m+1 by dsimp [k];omega] at t
  obtain ⟨z,hz,kz⟩ := closest k x
  have c := disjoint hy ey (m:=k) (by dsimp [k];omega) z hz
  have w := br_norm y (x-z)
  rw [br_sub,br_eq c.symm,sub_zero,kz] at w
  calc
    _ ≤ (2*‖y‖*tail k x)*(W.w (k+1)*W.w (n+n)) :=
      mul_le_mul w t (W.pos _).le ((norm_nonneg _).trans w)
    _ = 2*‖y‖*W.w (n+n)*(tail k x * W.w (k+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hx.2 _) (by have := W.pos (n+n);positivity)

theorem boundary_count (N : ℕ) [NeZero N] (m n : ℕ) :
    ((Finset.range N).filter (fun j : ℕ => m < rd N j+n ∧ rd N j ≤ m+n)).card ≤ 4*n := by
  have hi := rd_sum_self (N:=N) (fun p => if m < p+n ∧ p ≤ m+n then 1 else 0)
    (by intro p;split <;> norm_num)
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hi
  have sub : (Finset.range N).filter (fun p => m < p+n ∧ p ≤ m+n) ⊆
      Finset.Ico (m+1-n) (m+1+n) := by
    intro j hj
    have := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Ico.mpr (by omega)
  have l := Finset.card_le_card sub
  rw [Nat.card_Ico] at l
  apply (show _ ≤ 2 * ((Finset.range N).filter (fun p => m < p+n ∧ p ≤ m+n)).card
    by exact_mod_cast hi).trans
  omega

theorem local_rate (W : Weight) (hy : Off 0 n y) (ey : EvenOp y) (sy : IsSelfAdjoint y) :
    W.Rate ((shift N).S y) (8*(n:ℝ)*W.w (n+n)*‖y‖) := by
  intro x D hx m
  let a (j : ℕ) := (shift N).t j y
  let L := (Finset.range N).filter fun j : ℕ => rd N j + n ≤ m
  let R := (Finset.range N).filter fun j : ℕ => m+n < rd N j
  let F := (Finset.range N).filter fun j : ℕ => m < rd N j+n ∧ rd N j ≤ m+n
  have sa (s : Finset ℕ) : IsSelfAdjoint (∑ j ∈ s, a j) := by
    rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun j _ => (sy.map _).star_eq
  refine ⟨_,_,sa L,sa R,fun i g hg hi => Commute.sum_right L a g (fun j hj =>
    interior (hy.shift j) (Finset.mem_filter.mp hj).2 _ _ hg hi),
    fun z hz => Commute.sum_right R a z (fun j hj =>
      disjoint (hy.shift j) (ey.shift j) (Finset.mem_filter.mp hj).2 _ hz),?_⟩
  have split : (shift N).S y - ((∑ j ∈ L, a j) + ∑ j ∈ R, a j) = ∑ j ∈ F, a j := by
    unfold L R F
    rw [Shift.S,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
        ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [a]
    split_ifs <;> first | omega | abel
  rw [split,br_sum']
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (W.pos _).le).trans
  rw [Finset.sum_mul]
  have c : (F.card:ℝ) ≤ 4*n := by exact_mod_cast boundary_count N m n
  calc
    _ ≤ ∑ _j ∈ F, 2*‖y‖*W.w (n+n)*D := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [Shift.norm_t] using
        br_shift hx (hy.shift j) (ey.shift j) (Finset.mem_filter.mp hj).2.1
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have := W.pos (n+n)
      have hd := (norm_nonneg _).trans hx.1
      exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by ring)

end Weight
end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Differential inequalities for the distance to a local algebra -/

theorem Evolution.forward_deriv {A : Type*} [CStarAlgebra A] {K U : ℝ → A}
    (e : Evolution K U) (x : A) (t : ℝ) :
    HasDerivAt (fun v => adj (star (U v)) x)
      (Complex.I • br (K t) (adj (star (U t)) x)) t := by
  simp only [adj,star_star]
  convert ((e.der t).mul_const x).mul (e.der t).star using 1
  · rfl
  simp only [br,star_smul,star_mul,(e.sa t).star_eq,Complex.star_def,
    Complex.conj_I,neg_smul,mul_neg,mul_smul_comm,smul_mul_assoc,
    mul_assoc]
  module

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

def splitFlow (G H : Register N) (t : ℝ) (x : Register N) :=
  evolve G t (evolve H t x)

@[simp] theorem split_zero (G H x : Register N) : splitFlow G H 0 x = x := by
  simp [splitFlow]

theorem split_tail {G H : Register N} (a : IsSelfAdjoint G)
    (b : IsSelfAdjoint H) (c : Off 0 m G) (d : Exterior m H) (x : Register N) (t : ℝ) :
    tail m (splitFlow G H t x) ≤ tail m x := by
  obtain ⟨y,hy,he⟩ := closest m x
  have h : Off 0 m (splitFlow G H t y) := by
    unfold splitFlow evolve
    rw [adj_fixed (adj_star_mem (wave_unit b _)) (show Commute y (star (wave H t)) by
      rw [wave_star b];exact wave_comm (d y hy) _)]
    exact fun i g hg hi => evolve_comm a (c i g hg hi) (hy i g hg hi) _
  apply (tail_le h).trans_eq
  rw [splitFlow,splitFlow,evolve,evolve,evolve,evolve,← adj_sub,← adj_sub,
      adj_norm (adj_star_mem (wave_unit a t)),adj_norm (adj_star_mem (wave_unit b t)),he]

theorem split_deriv {G H : Register N} (a : IsSelfAdjoint G)
    (b : IsSelfAdjoint H) (x : Register N) (t : ℝ) :
    HasDerivAt (fun v => splitFlow G H (v-t) x) (Complex.I • br (G+H) x) t := by
  have u := (wave_adjoint_path a).derivative (evolve_deriv b x 0)
  rw [← sub_self t] at u
  have v := u.comp_sub_const t t
  simp only [sub_self,wave_zero,star_one,evolve_zero,adj_id] at v
  rw [show br x (-G) = br G x by unfold br;noncomm_ring] at v
  rw [br_add',smul_add,add_comm]
  exact v

variable {K U X : ℝ → Register N} {W : Weight} {J L : ℝ}

theorem tail_slope {t : ℝ} (h : HasDerivAt X (Complex.I • br (K t) (X t)) t)
    (r : W.Rate (K t) J) (a : W.Has (X t) D) (m : ℕ) (b : ℝ) (hb : J*D < b) :
    ∃ᶠ u in 𝓝[>] t, slope (fun v => tail m (X v)*W.w (m+1)) t u < b := by
  obtain ⟨G,H,g,k,c,d,v⟩ := r _ _ a m
  let w := W.w (m+1)
  have wp : 0 < w := W.pos _
  let F := fun u => w • (X u - splitFlow G H (u-t) (X t))
  have df : HasDerivAt F (w • (Complex.I • br (K t-(G+H)) (X t))) t := by
    rw [br_sub',smul_sub]
    exact (h.sub (split_deriv g k (X t) t)).const_smul w
  have f0 : F t = 0 := by simp [F]
  have q := df.tendsto_slope.norm
  have l : ‖w • (Complex.I • br (K t-(G+H)) (X t))‖ < b := by
    rw [norm_smul,norm_smul,Complex.norm_I,one_mul,Real.norm_eq_abs,abs_of_pos wp,mul_comm]
    exact lt_of_le_of_lt v hb
  apply Eventually.frequently
  filter_upwards [(q.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds l),self_mem_nhdsWithin]
    with u hu gu
  have ut : 0 < u-t := sub_pos.mpr gu
  change ‖slope F t u‖ < b at hu
  change ‖(u-t)⁻¹ • (F u - F t)‖ < b at hu
  rw [f0,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr ut), inv_mul_eq_div] at hu
  rw [slope_def_field]
  apply lt_of_le_of_lt _ hu
  apply div_le_div_of_nonneg_right _ ut.le
  rw [← sub_mul]
  dsimp only [F]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos wp,mul_comm w]
  apply mul_le_mul_of_nonneg_right _ wp.le
  exact (sub_le_sub_left (split_tail g k c d (X t) (u-t)) _).trans (tail_compare ..)

/-- Improvement of a provisional uniform bound.  On a finite time
interval the excess contracts by a factor strictly smaller than one. -/
theorem propagate_step (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t ∈ Icc 0 L, W.Rate (K t) J)
    (a : W.Has x D) {b : ℝ} (hb : 0 ≤ b)
    (v : ∀ t ∈ Icc 0 L, W.Has (adj (star (U t)) x) ((D+b)*Real.exp (J*t))) :
    ∀ t ∈ Icc 0 L, W.Has (adj (star (U t)) x)
      ((D+(1-Real.exp (-(J*L)))*b)*Real.exp (J*t)) := by
  intro t ht
  let X := fun u => adj (star (U u)) x
  have dx (u : ℝ) : HasDerivAt X (Complex.I • br (K u) (X u)) u :=
    e.forward_deriv x u
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun u => (dx u).continuousAt
  let B := fun u => D + (D+b)*(Real.exp (J*u)-1)
  have db (u : ℝ) : HasDerivAt B (J*((D+b)*Real.exp (J*u))) u := by
    convert (((((hasDerivAt_id' u).const_mul J).exp.sub_const 1).const_mul (D+b)).const_add D)
      using 1 <;> first | rfl | ring
  have z : B t ≤ (D+(1-Real.exp (-(J*L)))*b)*Real.exp (J*t) := by
    have c : Real.exp (-(J*L))*Real.exp (J*t) ≤ 1 := by
      rw [← Real.exp_add,Real.exp_le_one_iff]
      linarith [mul_le_mul_of_nonneg_left ht.2 hj]
    dsimp [B];linarith [mul_le_mul_of_nonneg_right c hb]
  refine ⟨?_,fun m => ?_⟩
  · rw [adj_norm (adj_star_mem (e.unit t))]
    apply a.1.trans (le_trans _ z)
    have hd := (norm_nonneg _).trans a.1
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hj ht.1))))
  apply le_trans _ z
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun u => tail m (X u)*W.w (m+1)) (B := B)
    (B' := fun u => J*((D+b)*Real.exp (J*u)))
    (((tail_cont _).comp cx).mul continuous_const).continuousOn ?_
    (continuous_iff_continuousAt.mpr fun u => (db u).continuousAt).continuousOn
    (fun u _ => (db u).hasDerivWithinAt)
    (fun u hu => tail_slope (dx u) (r u ⟨hu.1,hu.2.le⟩) (v u ⟨hu.1,hu.2.le⟩) m) ht
  simpa only [X,B,e.init,star_one,adj_id,mul_zero,Real.exp_zero,sub_self,add_zero] using a.2 m

theorem propagate (hj : 0 ≤ J) (e : Evolution K U) (r : ∀ t ∈ Icc 0 L, W.Rate (K t) J)
    (a : W.Has x D) (hl : 0 ≤ L) :
    W.Has (adj (star (U L)) x) (D * Real.exp (J*L)) := by
  let b := ‖x‖*W.w N
  let q := 1-Real.exp (-(J*L))
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hj hl)))
  have lt : q < 1 := sub_lt_self _ (Real.exp_pos _)
  have hd := (norm_nonneg _).trans a.1
  have hb : 0 ≤ b := mul_nonneg (by positivity) (W.pos _).le
  have v (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 L) :
      W.Has (adj (star (U t)) x) ((D+q^n*b) * Real.exp (J*t)) := by
    induction n generalizing t with
    | zero =>
      have u := Weight.of_off W (Off.full (j := 0) (x := adj (star (U t)) x) le_rfl)
        (adj_norm (adj_star_mem (e.unit _)) x).le
      apply u.mono
      rw [pow_zero,one_mul]
      exact (show b ≤ D+b by linarith).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
          (by have := ht.1; positivity)))
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact propagate_step hj e r a (by positivity) ih t ht
  refine ⟨by rw [adj_norm (adj_star_mem (e.unit _))]; exact a.1.trans (le_mul_of_one_le_right hd (Real.one_le_exp_iff.mpr (mul_nonneg hj hl))), fun m => ?_⟩
  have z := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq lt).mul_const b).const_add D
  have u := z.mul_const (Real.exp (J*L))
  rw [zero_mul,add_zero] at u
  exact ge_of_tendsto u (Filter.Eventually.of_forall fun n => (v n L (right_mem_Icc.mpr hl)).2 m)

theorem propagate_adjoint (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t ∈ Icc 0 L, W.Rate (K t) J)
    (a : W.Has x D) (hl : 0 ≤ L) :
    W.Has (adj (U L) x) (D * Real.exp (J*L)) := by
  have u := propagate hj (e.reverse L) (W := W)
    (fun t ht => (r (L-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).neg) a hl
  simpa only [sub_self,e.init,one_mul,star_star] using u

theorem propagate_both (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t, W.Rate (K t) J) (a : W.Has x D) (t : ℝ) :
    W.Has (adj (star (U t)) x) (D * Real.exp (J*|t|)) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact propagate hj e (fun t _ => r t) a ht
  · rw [abs_of_nonpos ht]
    simpa only [neg_neg] using propagate hj e.flip (fun t _ => (r _).neg) a
      (show 0 ≤ -t by linarith)

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### A volume-independent propagation estimate for the physical dynamics -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

variable {s : ℝ}

theorem inside_h (s : ℝ) : Off 1 1 (h N s) := by
  intro j g hg hj
  have v (k : ℤ) (hk : ((1:ℤ)-k).natAbs ≤ 1) : ¬Int.ModEq N j k :=
    fun e => (not_le_of_gt hj) ((rd_le (e.sub_left 1)).trans hk)
  apply h_comm
  · rcases hg with rfl|rfl
    · exact B_test (v _ (by decide)) _
    · exact C_test (v _ (by decide)) _ _
  · rcases hg with rfl|rfl
    · exact B_test (v _ (by decide)) _
    · exact C_test (v _ (by decide)) _ _

theorem Hrate (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) : exponential.Rate (H N s) 17 := by
  let x := h N s - (1/2:ℝ) • (1:Register N)
  have a : ‖x‖ ≤ 17/32 := by
    have p : IsStarProjection (h N 0) := by
      rw [h_0]
      exact ((p N).proj 0).one_sub.mul ((q N).proj 1).one_sub (cmp hN)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (h N 0) _).trans
    linarith [nh_diff (N:=N) (s:=s) ⟨hs.1,hs.2.trans (by norm_num)⟩,
      hs.2,centered p]
  have off : Off 1 1 x := fun _ _ hg hi =>
    (inside_h _ _ _ hg hi).sub_right ((Commute.one_right _).smul_right _)
  have ev : EvenOp x := (show Commute _ _ from Ph s).sub_right ((Commute.one_right _).smul_right _)
  have sa : IsSelfAdjoint x := (hself hN _).sub ((IsSelfAdjoint.all _).smul (star_one _))
  let y := (shift N).t (-1) x
  have fy : Off 0 1 y := by
    intro j g hg hj
    have u := off (1+j) _ (hg.shift 1) (by rw [show (1:ℤ)-(1+j)=0-j by omega];exact hj)
    show g*y=y*g
    simpa only [y,map_mul,Shift.add,neg_add_cancel,Shift.t0] using congrArg ((shift N).t (-1)) u.eq
  have t := Weight.local_rate exponential fy (ev.shift (-1)) (sa.map _)
  have w : exponential.Rate ((shift N).S x) 17 := by
    unfold y at t
    rw [Shift.S_t,Shift.norm_t] at t
    apply t.mono
    change 8 * (↑(1:ℕ):ℝ) * 2^(1+1) * ‖x‖ ≤ 17
    push_cast
    linarith
  intro z D hz m
  obtain ⟨G,F,h,k,l,b,u⟩ := w z D hz m
  refine ⟨G,F,h,k,l,b,?_⟩
  unfold x at u
  rw [Shift.S_sub,Shift.S_real,Shift.S_one,br_sub',br_sub',
    br_eq (((Commute.one_left z).smul_left _).smul_left _),sub_zero,← br_sub'] at u
  exact u

theorem small_time (k : ℕ) {t : ℝ} (ht : 32*t ≤ k) :
    Real.exp (17*t) * (k:ℝ)^16 ≤ (256:ℝ)^16 * 2^k := by
  let a := (k:ℝ)/20
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have h : a^16 ≤ Real.exp a * (16:ℕ).factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < (16:ℕ).factorial)).mp
      (Real.pow_div_factorial_le_exp a a0 16)
  have u : Real.exp (3/5) ≤ 2 := by
    have v : Real.exp (3/5)^5 ≤ 2^5 := by
      rw [← Real.exp_nat_mul,show (↑(5:ℕ):ℝ)*(3/5)=(↑(3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num) v
  have m : Real.exp (17*t)*Real.exp a ≤ 2^k := by
    rw [← Real.exp_add]
    apply (Real.exp_le_exp.mpr (show 17*t+a ≤ (k:ℝ)*(3/5) by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) k])).trans
    rw [Real.exp_nat_mul]
    gcongr
  calc
    _ = Real.exp (17*t) * (20^16*a^16) := by unfold a;ring
    _ ≤ Real.exp (17*t) * (20^16*(Real.exp a * (16:ℕ).factorial)) := by gcongr
    _ = (20^16*(↑(16:ℕ).factorial:ℝ)) * (Real.exp (17*t)*Real.exp a) := by ring
    _ ≤ _ := by gcongr;norm_num [Nat.factorial]

theorem physical_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {t r : ℝ} (ht : |t| ≤ r) (hr : 8 ≤ r) :
    tail m (evolve (H N s) t (V N)) * ((m:ℝ)+1)^16 ≤ 10*(32*r)^16 := by
  by_cases a : (m:ℝ)+1 ≤ 32*r
  · have n := tail_norm m (evolve (H N s) t (V N))
    rw [evolve_norm (Hself hN _)] at n
    have u := n.trans ((nV).trans (by norm_num : (3/2:ℝ) ≤ 10))
    exact mul_le_mul u (pow_le_pow_left₀ (by positivity) a _) (by positivity) (by norm_num)
  have e : exponential.Has (V N) 10 :=
    (Weight.of_off _ offV nV).mono (by change (3/2:ℝ)*2^2 ≤ 10; norm_num)
  have w := (propagate_both (J:=17) (by norm_num) (wave_path (Hself hN s))
    (fun _ => Hrate hN hs) e t).2 m
  change tail m (evolve (H N s) t (V N)) * 2^(m+1) ≤ 10*Real.exp (17*|t|) at w
  have z := small_time (m+1) (t:=|t|) (by push_cast;linarith)
  rw [Nat.cast_succ] at z
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(m+1))
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right w (by positivity)).trans
  rw [mul_assoc, mul_assoc (10:ℝ) _ ((2:ℝ)^_)]
  exact mul_le_mul_of_nonneg_left (z.trans (by gcongr;linarith)) (by norm_num)

end JW

end
end Theory.KitaevStrict
