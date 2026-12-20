import math.KitaevVacua

/-!
# Locality and finite-volume evolution

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Commutator`, `Complement`, `Distance`, `Support`, `Weight`, `Evolution`, `Perturb`, `Wave`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Commutators and binary pinching -/

section Basic
variable {A : Type*} [CStarAlgebra A] {g t x y : A}

def br (x y : A) := x*y-y*x

theorem br_eq (h : Commute x y) : br x y = 0 := sub_eq_zero.mpr h.eq
theorem br_rev (x y : A) : br y x = -(br x y) := (neg_sub ..).symm
theorem br_norm (x y : A) : ‖br x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  apply (norm_sub_le ..).trans
  linarith [norm_mul_le x y,norm_mul_le y x]

theorem br_sub (g x y : A) : br g (x-y) = br g x - br g y := by
  unfold br; noncomm_ring

theorem br_sub' (x y g : A) : br (x-y) g = br x g - br y g := by
  unfold br; noncomm_ring

theorem br_add (g x y : A) : br g (x+y) = br g x + br g y := by
  unfold br; noncomm_ring

theorem br_add' (x y g : A) : br (x+y) g = br x g + br y g := by
  unfold br; noncomm_ring

theorem br_smul (g x : A) (a : ℝ) : br g (a • x) = a • br g x := by
  rw [br,br,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem br_mul (g x y : A) : br g (x*y) = br g x * y + x * br g y := by
  unfold br; noncomm_ring

theorem br_mul' (x y g : A) : br (x*y) g = x * br y g + br x g * y := by
  unfold br; noncomm_ring

theorem br_sum {ι : Type*} (s : Finset ι) (f : ι → A) (g : A) :
    br g (∑ j ∈ s, f j) = ∑ j ∈ s, br g (f j) := by
  simp only [br,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem br_sum' {ι : Type*} (s : Finset ι) (f : ι → A) (g : A) :
    br (∑ j ∈ s, f j) g = ∑ j ∈ s, br (f j) g := by
  simp only [br,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem unit_norm (hu : star x * x = 1) : ‖x‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h|h
  · rw [Subsingleton.elim x 0,norm_zero];norm_num
  have t := CStarRing.norm_star_mul_self (x := x)
  rw [hu,norm_one] at t
  nlinarith

theorem normL (hx : ‖x‖ ≤ 1) (y : A) : ‖x * y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

theorem normR (x : A) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

theorem unitL (h : star x * x = 1) (y : A) : ‖x * y‖ = ‖y‖ := by
  refine (normL (unit_norm h) _).antisymm ?_
  simpa only [← mul_assoc,h,one_mul] using normL
    (show ‖star x‖ ≤ 1 by rw [norm_star]; exact unit_norm h) (x*y)

theorem unitR (x : A) (h : y * star y = 1) : ‖x * y‖ = ‖x‖ := by
  rw [← norm_star,star_mul,unitL (by rw [star_star,h]),norm_star]

def Compatible (g t : A) : Prop := Commute g t ∨ g*t = -(t*g)

def avg (g x : A) := (1/2:ℝ) • (x + g*x*g)

theorem avg_comm (h : g*g=1) (x : A) : Commute g (avg g x) := by
  show g * _ = _ * g
  rw [avg,mul_smul_comm, smul_mul_assoc,mul_add,← mul_assoc g (g*x),← mul_assoc g g,h,
    one_mul,add_mul, mul_assoc _ g g,h,mul_one, add_comm]

theorem avg_norm (h : ‖g‖ ≤ 1) (x : A) : ‖avg g x‖ ≤ ‖x‖ := by
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith [norm_add_le x (g*x*g),normR (g*x) h,normL h x]

theorem avg_diff (h : ‖g‖ ≤ 1) (e : g*g=1) (x : A) : ‖avg g x - x‖ ≤ ‖br g x‖ := by
  have v : avg g x - x = (1/2:ℝ) • (br g x * g) := by
    rw [avg,br,sub_mul,mul_assoc x,e,mul_one]
    module
  rw [v,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith [normR (br g x) h,norm_nonneg (br g x)]

theorem avg_sa (hg : star g = g) (hx : IsSelfAdjoint x) : IsSelfAdjoint (avg g x) := by
  show star _ = _
  rw [avg,star_smul,star_trivial,star_add,star_mul,star_mul,hg,hx.star_eq,mul_assoc]

theorem sandwich_br (h : Compatible t g) (x : A) :
    ‖br t (g*x*g)‖ = ‖g*br t x*g‖ := by
  have a : br t (g*x*g) = t*g*x*g - g*x*(g*t) := by unfold br; noncomm_ring
  rw [a]
  rcases h with h|h
  · congr 1
    rw [br,mul_sub,sub_mul,mul_assoc g (x*t) g,mul_assoc x,h.eq]
    noncomm_ring
  · rw [h, ← norm_neg (g * br t x * g)]
    congr 1
    rw [br, mul_sub,sub_mul,mul_assoc g (x*t) g,mul_assoc x,h]
    noncomm_ring

theorem avg_br (h : Compatible t g) (hg : ‖g‖ ≤ 1) (x : A) :
    ‖br t (avg g x)‖ ≤ ‖br t x‖ := by
  rw [avg,br_smul,br_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith [norm_add_le (br t x) (br t (g*x*g)), sandwich_br h x,
    normR (g*br t x) hg,normL hg (br t x)]

theorem avg_preserve (h : Compatible t g) (hg : ‖g‖ ≤ 1) (e : Commute t x) :
    Commute t (avg g x) := by
  have u := avg_br h hg x
  rw [br_eq e,norm_zero] at u
  exact sub_eq_zero.mp (norm_le_zero_iff.mp u)

end Basic

namespace JW

variable {N : ℕ} [NeZero N] {g t x : Register N} {i j : ℤ}

def Site (N : ℕ) [NeZero N] (i : ℤ) (g : Register N) := g=B N i ∨ g=C N i
theorem siteB (i : ℤ) : Site N i (B N i) := .inl rfl
theorem siteC (i : ℤ) : Site N i (C N i) := .inr rfl

theorem Site.modEq (h : Site N i g) (e : Int.ModEq N i j) : Site N j g := by
  rw [Site,← Bperiod e, ← Cperiod e]; exact h

theorem Site.shift (h : Site N i g) (j : ℤ) : Site N (j+i) ((JW.shift N).t j g) := by
  rcases h with rfl|rfl <;> simp [Site]

theorem Site.sa (h : Site N i g) : star g = g := by rcases h with rfl|rfl <;> simp
theorem Site.sq (h : Site N i g) : g*g = 1 := by rcases h with rfl|rfl <;> simp
theorem Site.norm (h : Site N i g) : ‖g‖ ≤ 1 := unit_norm (by rw [h.sa,h.sq])

theorem Site.compat (h : Site N i g) (k : Site N j t) : Compatible g t := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · by_cases u : Int.ModEq N i j
    · exact .inl (by rw [Bperiod u]; exact Commute.refl _)
    · exact .inr (BB u)
  · exact .inr (BC ..)
  · exact .inr (CB ..)
  · by_cases u : Int.ModEq N i j
    · exact .inl (by rw [Cperiod u]; exact Commute.refl _)
    · exact .inr (CC u)

theorem PiC (j : ℤ) : C N j * parityOp N = -(parityOp N * C N j) := by
  have a : B N j * Z N j = Complex.I • C N j := by
    rw [Z,test,add_zero,mul_smul_comm,← mul_assoc,Bsq,one_mul]
  apply smul_right_injective (Register N) Complex.I_ne_zero
  dsimp only
  rw [← smul_mul_assoc,smul_neg,← mul_smul_comm,← a,mul_assoc,← (PiZ j).eq,
    ← mul_assoc,PiB,neg_mul,mul_assoc]

theorem Site.anti (h : Site N i g) : g*parityOp N = -(parityOp N * g) := by
  rcases h with rfl|rfl
  · exact PiB _
  · exact PiC _

theorem Site.par (h : Site N i g) : Compatible (parityOp N) g :=
  .inr (by rw [h.anti,neg_neg])

theorem Pi_sq : parityOp N * parityOp N = 1 := by
  suffices ∀ n, stack (Z N) n * stack (Z N) n = 1 from this N
  intro n
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    have c : Commute (Z N n) (stack (Z N) n) := stackC (fun _ _ => tt_comm ..)
    rw [stack,← mul_assoc,mul_assoc _ (Z N n),c.eq,← mul_assoc,ih,one_mul,Zsq]

theorem Pi_norm : ‖parityOp N‖ ≤ 1 := unit_norm (by rw [Pi_self,Pi_sq])

def EvenOp (x : Register N) := Commute (parityOp N) x

theorem EvenOp.avg (ex : EvenOp x) (hg : Site N i g) : EvenOp (KitaevStrict.avg g x) :=
  avg_preserve hg.par hg.norm ex

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Conditional expectations and commutation on complementary sites -/

namespace JW

variable {N : ℕ} [NeZero N] {x y g t : Register N} {i j : ℤ}

theorem Site.distinct (hg : Site N i g) (ht : Site N j t) (hne : g ≠ t) :
    g*t=-(t*g) := by
  rcases hg with rfl|rfl <;> rcases ht with rfl|rfl
  · exact BB (fun h => hne (Bperiod h))
  · exact BC ..
  · exact CB ..
  · exact CC (fun h => hne (Cperiod h))

theorem complement_step (hg : Site N i g) (y : Register N) :
    Commute g (parityOp N * g * (y-avg g y)) := by
  have a : g * (y-avg g y) = -((y-avg g y)*g) := by
    rw [avg,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
      ← mul_assoc g (g*y),← mul_assoc g g,hg.sq,one_mul,mul_assoc _ g g,hg.sq,mul_one]
    module
  apply comm_two _ a
  rw [← mul_assoc,hg.anti,neg_mul]

theorem complement_ind (hx : EvenOp x) (s : Finset (Register N))
    (h : ∀ g ∈ s, (∃ i : ℤ, Site N i g) ∧ Commute g x)
    (hy : ∀ i g, Site N i g → g ∉ s → Commute g y) : Commute x y := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
    obtain ⟨z,hz⟩ := Ztests.scalar (N := N)
      (fun i => ((Commute.one_left _).add_left
        (((hy _ _ (siteB (i+0)) (by simp)).mul_left (hy _ _ (siteC i) (by simp))).smul_left
          Complex.I)).smul_left _) (fun i => hy _ _ (siteC i) (by simp))
    rw [hz]
    exact (Commute.one_right _).smul_right _
  | @insert g s gn ih =>
    obtain ⟨⟨i,hi⟩,hcx⟩ := h g (Finset.mem_insert_self ..)
    have u := fun (k : Register N) (hk : k ∈ s) => h k (Finset.mem_insert_of_mem hk)
    have a : ∀ j t, Site N j t → t ∉ s → Commute t (avg g y) := by
      intro j t ht hs
      by_cases v : t=g
      · rw [v];exact avg_comm hi.sq _
      · exact avg_preserve (ht.compat hi) hi.norm (hy _ _ ht (by simp [hs,v]))
    have b : ∀ j t, Site N j t → t ∉ s → Commute t (parityOp N*g*(y-avg g y)) := by
      intro j t ht hs
      by_cases v : t=g
      · rw [v];exact complement_step hi _
      · exact (show Commute t (parityOp N*g) from comm_two ht.anti (ht.distinct hi v)).mul_right
          ((hy _ _ ht (by simp [hs,v])).sub_right (a j t ht hs))
    have c := (hcx.symm.mul_right (show Commute x (parityOp N) from Commute.symm hx)).mul_right
      (ih u b)
    have v : g * parityOp N * (parityOp N*g*(y-avg g y)) = y-avg g y := by
      rw [← mul_assoc, ← mul_assoc,mul_assoc g (parityOp N) (parityOp N),Pi_sq,mul_one,
        hi.sq,one_mul]
    rw [v] at c
    simpa only [sub_add_cancel] using c.add_right (ih u a)

theorem commute_of_even (hx : EvenOp x)
    (h : ∀ i g, Site N i g → Commute g x ∨ Commute g y) : Commute x y := by
  classical
  let s := Finset.range N
  let f := (s.image fun j : ℕ => B N j) ∪ (s.image fun j : ℕ => C N j)
  refine complement_ind hx (f.filter (fun g => Commute g x)) ?_ ?_
  · intro g hg
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hg
    refine ⟨?_,v⟩
    rcases Finset.mem_union.mp u with u|u
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
      exact ⟨_,siteB _⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
      exact ⟨_,siteC _⟩
  · intro i g hg hs
    refine (h i g hg).resolve_left ?_
    intro u
    apply hs
    refine Finset.mem_filter.mpr ⟨?_,u⟩
    obtain ⟨j,lo,hi,he⟩ := inside_full (N := N) (a := 0) (i := i)
    have v : j.toNat ∈ s := Finset.mem_range.mpr (by omega)
    have w : Site N (j.toNat : ℤ) g := by rw [Int.toNat_of_nonneg lo]; exact hg.modEq he
    rcases w with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem (fun j : ℕ => B N j) v)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j : ℕ => C N j) v)

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Distance and summation on the periodic chain -/

open scoped Classical

theorem rd_exists (N : ℕ) (i : ℤ) :
    ∃ d : ℕ, ∃ j : ℤ, Int.ModEq N i j ∧ j.natAbs = d :=
  ⟨i.natAbs,i,Int.ModEq.refl _,rfl⟩

def rd (N : ℕ) (i : ℤ) : ℕ := Nat.find (rd_exists N i)

variable {N : ℕ} {i j : ℤ}

theorem rd_repr (N : ℕ) (i : ℤ) :
    ∃ j : ℤ, Int.ModEq N i j ∧ j.natAbs = rd N i := Nat.find_spec (rd_exists N i)

theorem rd_le (e : Int.ModEq N i j) : rd N i ≤ j.natAbs :=
  Nat.find_min' (rd_exists N i) ⟨j,e,rfl⟩

theorem rd_abs (N : ℕ) (i : ℤ) : rd N i ≤ i.natAbs := rd_le (Int.ModEq.refl _)

@[simp] theorem rd_zero (N : ℕ) : rd N 0 = 0 := Nat.eq_zero_of_le_zero (rd_abs ..)

theorem rd_mod_le (e : Int.ModEq N i j) : rd N i ≤ rd N j := by
  obtain ⟨k,hk,h⟩ := rd_repr N j
  exact (rd_le (e.trans hk)).trans_eq h

theorem rd_mod (e : Int.ModEq N i j) : rd N i = rd N j :=
  (rd_mod_le e).antisymm (rd_mod_le e.symm)

theorem rd_n (N : ℕ) (i : ℤ) : rd N (-i) ≤ rd N i := by
  obtain ⟨k,hk,h⟩ := rd_repr N i
  exact (rd_le hk.neg).trans_eq (by rw [Int.natAbs_neg,h])

@[simp] theorem rd_neg (N : ℕ) (i : ℤ) : rd N (-i) = rd N i :=
  (rd_n N i).antisymm (by simpa using rd_n N (-i))

theorem rd_symm (N : ℕ) (i j : ℤ) : rd N (i-j) = rd N (j-i) := by
  rw [← rd_neg _ (i-j),neg_sub]

theorem rd_add (N : ℕ) (i j : ℤ) : rd N (i+j) ≤ rd N i + rd N j := by
  obtain ⟨k,hk,h⟩ := rd_repr N i
  obtain ⟨l,hl,g⟩ := rd_repr N j
  exact (rd_le (hk.add hl)).trans ((Int.natAbs_add_le ..).trans_eq (by rw [h,g]))

theorem rd_tri (N : ℕ) (i j : ℤ) : rd N i ≤ rd N (i-j) + rd N j :=
  by simpa using rd_add N (i-j) j

theorem rd_lt [NeZero N] (i : ℤ) : rd N i < N := by
  obtain ⟨j,h,k,v⟩ := inside_full (N := N) (a := 0) (i := i)
  exact lt_of_le_of_lt (rd_le v) (by omega)

variable [NeZero N]

theorem rd_sum (i : ℤ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ j ∈ Finset.range N, f (rd N (i-j)) ≤ 2 * ∑ k ∈ Finset.range N, f k := by
  choose z hz ha using fun j : ℕ => rd_repr N (i-j)
  let m (j : ℕ) := (rd N (i-j),decide (0 ≤ z j))
  have inj : Set.InjOn m (Finset.range N : Set ℕ) := by
    intro j hj k hk he
    have t := congrArg Prod.fst he
    have v := congrArg Prod.snd he
    change rd N (i-j) = rd N (i-k) at t
    change decide (0 ≤ z j) = decide (0 ≤ z k) at v
    have c : z j = z k := by
      simp only [decide_eq_decide] at v
      have := ha j
      have := ha k
      omega
    have w := ((hz j).trans (c ▸ (hz k).symm)).sub_left i
    rw [sub_sub_cancel, sub_sub_cancel] at w
    have := Finset.mem_range.mp hj
    have := Finset.mem_range.mp hk
    have := mod_ident w (by omega) (by omega)
    omega
  have sub : Finset.image m (Finset.range N) ⊆ Finset.range N ×ˢ (Finset.univ : Finset Bool) := by
    intro a h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (rd_lt _),Finset.mem_univ _⟩
  calc
    _ = ∑ j ∈ Finset.image m (Finset.range N), f j.1 := (Finset.sum_image inj).symm
    _ ≤ ∑ j ∈ Finset.range N ×ˢ (Finset.univ : Finset Bool), f j.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => hf _
    _ = _ := by rw [Finset.sum_product]; simp [← Finset.mul_sum]

theorem rd_sum_self (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ j ∈ Finset.range N, f (rd N j) ≤ 2 * ∑ k ∈ Finset.range N, f k := by
  simpa using rd_sum (N := N) 0 f hf

theorem rd_count (i : ℤ) (m : ℕ) :
    ((Finset.range N).filter (fun j : ℕ => rd N (i-j) ≤ m)).card ≤ 2 * (m+1) := by
  have hi := rd_sum (N := N) i (fun n => if n ≤ m then 1 else 0) (by intro n;split <;> norm_num)
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hi
  have sub : (Finset.range N).filter (fun j => j ≤ m) ⊆ Finset.range (m+1) :=
    fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
  have l := Finset.card_le_card sub
  rw [Finset.card_range] at l
  exact (show _ ≤ 2 * ((Finset.range N).filter (fun j => j ≤ m)).card by exact_mod_cast hi).trans
    (Nat.mul_le_mul_left _ l)

theorem decay_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, 1/((k:ℝ)+1)^2) ≤ 2 := by
  have v (m : ℕ) : (∑ k ∈ Finset.range m, 1/((k:ℝ)+1)^2) ≤ 2-2/((m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      apply (add_le_add_left ih _).trans
      field_simp
      nlinarith
  exact (v n).trans (sub_le_self _ (by positivity))

theorem decay_ring :
    (∑ j ∈ Finset.range N, 1/((rd N j:ℝ)+1)^2) ≤ 4 :=
  (rd_sum_self (fun n => 1/((n:ℝ)+1)^2) (fun _ => by positivity)).trans
    (by linarith [decay_sum N])

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Local operators and polynomial tails -/

namespace JW
variable {N : ℕ} [NeZero N] {m n k : ℕ} {i j : ℤ} {x y : Register N} {D : ℝ}

def Off (j : ℤ) (m : ℕ) (x : Register N) : Prop :=
  ∀ i g, Site N i g → m < rd N (j-i) → Commute g x

theorem Off.mono (h : Off j m x) (a : m ≤ n) : Off j n x :=
  fun i g hg hi => h i g hg (lt_of_le_of_lt a hi)

theorem Off.full (h : N ≤ m) : Off j m x :=
  fun i _ _ hi => False.elim (by have := rd_lt (N := N) (j-i); omega)

theorem Off.sub (h : Off j m x) (e : Off j m y) : Off j m (x-y) :=
  fun i g hg hi => (h i g hg hi).sub_right (e i g hg hi)

theorem Off.shift (j : ℤ) (h : Off 0 m x) : Off j m ((JW.shift N).t j x) := by
  intro i g hg hi
  have v := h (-j+i) _ (hg.shift (-j)) (by rw [show 0-(-j+i)=j-i by omega];exact hi)
  change g*_ = _*g
  simpa only [map_mul, Shift.add,add_neg_cancel,Shift.t0] using congrArg ((JW.shift N).t j) v.eq

theorem Off.near (h : Off 0 m x) (hN : 1 < N) (hn : m+1 ≤ n) :
    (system hN).Near (-n:ℤ) (2*n) x := by
  intro i hi
  have a (j : ℤ) (hj : i ≤ j) (hk : j ≤ i+1) : m < rd N (0-j) := by
    rw [zero_sub,rd_neg]
    by_contra! t
    obtain ⟨l,hl,ha⟩ := rd_repr N j
    exact hi ⟨l-(j-i),by omega, by omega,
      by simpa only [sub_sub_cancel] using hl.sub_right (j-i)⟩
  have b := h i _ (siteB _) (a i (by omega) (by omega))
  have c := h i _ (siteC _) (a i (by omega) (by omega))
  have d := h (i+1) _ (siteB _) (a _ (by omega) (by omega))
  refine ⟨?_,?_,c⟩
  · change Commute (plusP (Z N i)) x
    rw [Z,test,add_zero]
    exact ((Commute.one_left _).add_left ((b.mul_left c).smul_left _)).smul_left _
  · exact ((Commute.one_left _).add_left
      ((d.mul_left c).smul_left (-Complex.I))).smul_left (1/2:ℝ)

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Even interactions and a weighted commutator estimate -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m : ℕ} {D : ℝ}

theorem EvenOp.shift (hx : EvenOp x) (j : ℤ) : EvenOp ((JW.shift N).t j x) := by
  let v := (JW.shift N).t j (parityOp N)
  have hv (i : ℤ) (g : Register N) (hg : Site N i g) : g*v=-(v*g) := by
    simpa only [v,map_mul,map_neg,Shift.add,add_neg_cancel,Shift.t0] using
      congrArg ((JW.shift N).t j) (hg.shift (-j)).anti
  have a (i : ℤ) (g : Register N) (hg : Site N i g) : Commute g (parityOp N*v) :=
    comm_two hg.anti (hv i g hg)
  obtain ⟨z,hz⟩ := Ztests.scalar (N := N)
    (fun i => ((Commute.one_left _).add_left
      (((a _ _ (siteB (i+0))).mul_left (a _ _ (siteC i))).smul_left Complex.I)).smul_left _)
    (fun i => a _ _ (siteC i))
  have t : Commute v ((JW.shift N).t j x) := by
    simpa only [map_mul] using! congrArg ((JW.shift N).t j) (Commute.eq hx)
  have b : Commute (parityOp N*v) ((JW.shift N).t j x) := by
    rw [hz]
    exact (Commute.one_left _).smul_left _
  have sq : v*v=1 := by dsimp only [v];rw [← map_mul, Pi_sq,map_one]
  have w := b.mul_left t
  rw [mul_assoc,sq,mul_one] at w
  exact w

/-- Submultiplicative weights on distance. -/
structure Weight where
  w : ℕ → ℝ
  lo : ∀ d, 1 ≤ w d
  mono : Monotone w
  mul : ∀ a b, w (a+b) ≤ w a * w b

def exponential : Weight where
  w d := 2^d
  lo d := one_le_pow₀ (by norm_num)
  mono _ _ h := pow_le_pow_right₀ (by norm_num) h
  mul a b := (pow_add (2:ℝ) a b).le

namespace Weight
variable (W : Weight)
theorem pos (d : ℕ) : 0 < W.w d := lt_of_lt_of_le zero_lt_one (W.lo _)
end Weight

/-- The linear space of radius-m observables in the graded representation. -/
def insideSpace (N : ℕ) [NeZero N] (m : ℕ) : Submodule ℝ (Register N) where
  carrier := {x | Off 0 m x}
  zero_mem' _ _ _ _ := Commute.zero_right _
  add_mem' h k i g hg hi := (h i g hg hi).add_right (k i g hg hi)
  smul_mem' c _ h i g hg hi := (h i g hg hi).smul_right c

def tail (m : ℕ) (x : Register N) : ℝ := ‖(insideSpace N m).mkQL x‖

theorem tail_inf (m : ℕ) (x : Register N) :
    tail m x = Metric.infDist x (insideSpace N m : Set (Register N)) :=
  QuotientAddGroup.norm_mk (S:=(insideSpace N m).toAddSubgroup) _

theorem tail_nn (m : ℕ) (x : Register N) : 0 ≤ tail m x := norm_nonneg _

theorem tail_le (h : Off 0 m y) : tail m x ≤ ‖x-y‖ := by
  rw [tail_inf, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (show y ∈ insideSpace N m from h)

theorem tail_norm (m : ℕ) (x : Register N) : tail m x ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le _ _

theorem closest (m : ℕ) (x : Register N) :
    ∃ y : Register N, Off 0 m y ∧ ‖x-y‖ = tail m x := by
  obtain ⟨y,hy,h⟩ := (insideSpace N m).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,(insideSpace N m).zero_mem⟩ x
  exact ⟨y, hy, by rw [tail_inf,h,dist_eq_norm]⟩

theorem tail_cont (m : ℕ) : Continuous (tail (N:=N) m) :=
  (insideSpace N m).mkQL.continuous.norm

theorem tail_compare (m : ℕ) (x y : Register N) :
    tail m x - tail m y ≤ ‖x-y‖ := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← map_sub]
  exact tail_norm ..

namespace Weight
variable {W : Weight}

def Has (W : Weight) (x : Register N) (D : ℝ) : Prop :=
  ‖x‖ ≤ D ∧ ∀ m, tail m x * W.w (m+1) ≤ D

theorem Has.mono {b : ℝ} (h : W.Has x D) (v : D ≤ b) : W.Has x b :=
  ⟨h.1.trans v, fun m => (h.2 m).trans v⟩

theorem of_off (W : Weight) (h : Off 0 m x) (n : ‖x‖ ≤ D) :
    W.Has x (D*W.w m) := by
  have hd := (norm_nonneg _).trans n
  have hd' := n.trans (le_mul_of_one_le_right hd (W.lo m))
  refine ⟨hd', fun k => ?_⟩
  rcases lt_or_ge k m with e|e
  · exact mul_le_mul ((tail_norm ..).trans n) (W.mono e) (W.pos _).le hd
  · have r := tail_le (x:=x) (h.mono e)
    rw [sub_self,norm_zero] at r
    exact (mul_nonpos_of_nonpos_of_nonneg r (W.pos _).le).trans ((norm_nonneg _).trans hd')

end Weight

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Unitary paths, conjugation and the Heisenberg derivative -/

variable {A : Type*} [CStarAlgebra A]

def adj (u x : A) := star u * x * u

section Adj
variable {u v x y : A}

@[simp] theorem adj_id (x : A) : adj 1 x = x := by simp [adj]
@[simp] theorem adj_zero (u : A) : adj u 0 = 0 := by simp [adj]
theorem adj_add (u x y : A) : adj u (x+y) = adj u x + adj u y := by
  simp [adj,mul_add,add_mul]
theorem adj_sub (u x y : A) : adj u (x-y) = adj u x - adj u y := by
  simp [adj,mul_sub,sub_mul]
theorem adj_smul (u x : A) (a : ℝ) : adj u (a • x) = a • adj u x := by
  simp [adj]
theorem adj_c (u x : A) (a : ℂ) : adj u (a • x) = a • adj u x := by
  simp [adj]
theorem adj_star (u x : A) : star (adj u x) = adj u (star x) := by
  simp [adj,mul_assoc]
theorem adj_sa (u : A) (h : IsSelfAdjoint x) : IsSelfAdjoint (adj u x) :=
  (adj_star ..).trans (by rw [h.star_eq])
theorem adj_comp (u v x : A) : adj v (adj u x) = adj (u*v) x := by
  simp [adj,mul_assoc]
theorem adj_mul (hu : u ∈ unitary A) (x y : A) : adj u (x*y) = adj u x * adj u y := by
  simp only [adj,mul_assoc]
  rw [← mul_assoc u (star u),hu.2,one_mul]
theorem adj_br (hu : u ∈ unitary A) (x y : A) : adj u (br x y) = br (adj u x) (adj u y) := by
  rw [br,adj_sub,adj_mul hu,adj_mul hu,br]
theorem adj_norm (hu : u ∈ unitary A) (x : A) : ‖adj u x‖ = ‖x‖ := by
  rw [adj,unitR _ hu.2,unitL (by rw [star_star,hu.2])]
theorem adj_cancel (hu : u ∈ unitary A) (x : A) : adj u (adj (star u) x) = x := by
  rw [adj_comp,hu.1,adj_id]
theorem adj_cancel' (hu : u ∈ unitary A) (x : A) : adj (star u) (adj u x) = x := by
  rw [adj_comp,hu.2,adj_id]
theorem adj_fixed (hu : u ∈ unitary A) (h : Commute x u) : adj u x = x := by
  rw [adj,mul_assoc,h.eq,← mul_assoc,hu.1,one_mul]
theorem adj_star_mem (hu : u ∈ unitary A) : star u ∈ unitary A := by
  rw [Unitary.mem_iff,star_star]; exact ⟨hu.2,hu.1⟩
theorem adj_comm (hu : u ∈ unitary A) (h : Commute x y) : Commute (adj u x) (adj u y) :=
  by show _*_=_*_;rw [← adj_mul hu,← adj_mul hu,h.eq]

end Adj

structure Evolution (K U : ℝ → A) : Prop where
  init : U 0 = 1
  sa : ∀ t, IsSelfAdjoint (K t)
  unit : ∀ t, U t ∈ unitary A
  der : ∀ t, HasDerivAt U (Complex.I • (K t * U t)) t

namespace Evolution
variable {K U : ℝ → A} (e : Evolution K U)
include e

theorem cont : Continuous U := continuous_iff_continuousAt.mpr fun t => (e.der t).continuousAt

theorem derivative {X : ℝ → A} {t : ℝ} {d : A} (h : HasDerivAt X d t) :
    HasDerivAt (fun v => adj (U v) (X v))
      (adj (U t) (d + Complex.I • br (X t) (K t))) t := by
  have a := (((e.der t).star.mul h).mul (e.der t))
  convert a using 1
  · rfl
  change adj (U t) (d + Complex.I • br (X t) (K t)) =
    (star (Complex.I • (K t * U t)) * X t + star (U t) * d)*U t +
      star (U t) * X t * (Complex.I • (K t * U t))
  simp only [adj,br,star_smul,star_mul,(e.sa t).star_eq,Complex.star_def,
    Complex.conj_I,neg_smul,mul_add,add_mul,neg_mul,mul_smul_comm,smul_mul_assoc,
    mul_sub,sub_mul,mul_assoc]
  module

theorem deriv_adj (x : A) (t : ℝ) : HasDerivAt (fun v => adj (U v) x)
    (Complex.I • adj (U t) (br x (K t))) t := by
  simpa only [zero_add,adj_c] using e.derivative (hasDerivAt_const t x)

theorem deriv_br (g x : A) (t : ℝ) : HasDerivAt (fun v => br (adj (U v) g) x)
    (Complex.I • adj (U t) (br (br g (K t)) (adj (star (U t)) x))) t := by
  rw [adj_br (e.unit t),adj_cancel (e.unit t)]
  simpa only [br,smul_mul_assoc,mul_smul_comm,smul_sub] using!
    ((e.deriv_adj g t).mul_const x).sub ((e.deriv_adj g t).const_mul x)

theorem reverse (s : ℝ) :
    Evolution (fun t => -K (s-t)) (fun t => U (s-t)*star (U s)) where
  init := by rw [sub_zero,(e.unit _).2]
  sa t := (e.sa _).neg
  unit t := mul_mem (e.unit _) (adj_star_mem (e.unit _))
  der t := by
    have h := (e.der (s-t)).scomp t ((hasDerivAt_id' t).const_sub s)
    simpa only [Function.comp_def,neg_smul,one_smul,neg_mul,smul_mul_assoc,smul_neg,mul_assoc]
      using! h.mul_const (star (U s))

theorem flip : Evolution (fun t => -K (-t)) (fun t => U (-t)) := by
  simpa only [zero_sub,e.init,star_one,mul_one] using e.reverse 0

end Evolution

theorem deriv_norm_bound {f d : ℝ → A} {a b C : ℝ}
    (h : ∀ t, HasDerivAt f (d t) t) (v : ∀ t ∈ Icc a b, ‖d t‖ ≤ C) (hab : a ≤ b) :
    ‖f b - f a‖ ≤ C*(b-a) := by
  have z (t : ℝ) : HasDerivAt (fun s => f s - f a) (d t) t := (h t).sub_const _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => f t - f a) (f' := d)
    (B := fun t => C*(t-a)) (B' := fun _ => C)
    (fun t _ => (z t).continuousAt.continuousWithinAt)
    (fun t _ => (z t).hasDerivWithinAt) (by simp)
    (fun t => by simpa using (((hasDerivAt_id' t).sub_const a).const_mul C))
    (fun t ht => v t ⟨ht.1,ht.2.le⟩) (right_mem_Icc.mpr hab)

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### A bounded perturbation density and the local supercharge -/

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {i : ℤ} {g : Register N}

/-- The linear perturbation. The quadratic term in the path is scalar. -/
def V (N : ℕ) [NeZero N] :=
  (1-(p N).e 0)+(1-(q N).e 1)-(1/2:ℝ) • (1 : Register N)
def totalV (N : ℕ) [NeZero N] := (shift N).S (V N)

theorem h_form (s : ℝ) :
    h N s = h N 0 + s • V N + (s^2/2) • (1:Register N) := by
  rw [h_0]
  rfl

theorem H_form (s : ℝ) :
    H N s = H N 0 + s • totalV N + (s^2/2*N) • (1:Register N) := by
  rw [H,h_form,Shift.S_add,Shift.S_add,Shift.S_real,Shift.S_real,Shift.S_one,smul_smul]
  rfl

theorem H_deriv (s : ℝ) : HasDerivAt (H N)
    (totalV N + (s*N) • (1 : Register N)) s := by
  have a : HasDerivAt (fun v : ℝ => v^2/2*N) (s*N) s := by
    convert ((((hasDerivAt_id' s).pow 2).div_const (2:ℝ)).mul_const (N:ℝ)) using 1 <;> first | rfl | norm_num
  have t := (((hasDerivAt_id' s).smul_const (totalV N)).const_add (H N 0)).add
    (a.smul_const (1 : Register N))
  simp only [one_smul] at t
  rw [show (H N) = (fun v : ℝ => H N 0 + v • totalV N + (v^2/2*N) • (1:Register N)) from funext H_form]
  exact t

theorem continuous_H : Continuous (H N) :=
  continuous_iff_continuousAt.mpr fun t => (H_deriv t).continuousAt

theorem Vself : IsSelfAdjoint (V N) := by
  show star _ = _
  simp only [V, star_sub,star_add,star_one,ps ((p N).proj _),ps ((q N).proj _),
    star_smul,star_trivial]

theorem vself : IsSelfAdjoint (totalV N) := by
  show star _ = _
  rw [totalV,Shift.S_star,Vself.star_eq]

theorem p_comm {x : Register N} (b : Commute x (Z N 0)) :
    Commute x (1-(p N).e 0) :=
  negR (((Commute.one_right _).add_right b).smul_right (1/2:ℝ))

theorem q_comm {x : Register N} (b : Commute x (X N 1)) :
    Commute x (1-(q N).e 1) :=
  negR (((Commute.one_right _).add_right b).smul_right (1/2:ℝ))

theorem V_comm {x : Register N} (a : Commute x (Z N 0)) (b : Commute x (X N 1)) :
    Commute x (V N) :=
  ((p_comm a).add_right (q_comm b)).sub_right ((Commute.one_right _).smul_right _)

theorem h_comm {x : Register N} (a : Commute x (Z N 0)) (b : Commute x (X N 1)) (s : ℝ) :
    Commute x (h N s) := by
  rw [h_form,h_0]
  exact (((p_comm a).mul_right (q_comm b)).add_right ((V_comm a b).smul_right s)).add_right
    ((Commute.one_right _).smul_right _)

theorem PiX : Commute (parityOp N) (X N 1) := by
  apply Commute.symm
  exact (show Commute (B N (1+1)*C N 1) (parityOp N) from by
    show _*_=_*_
    rw [mul_assoc,PiC,mul_neg,← mul_assoc,PiB,neg_mul,neg_neg,mul_assoc]).smul_left (-Complex.I)

theorem PiV : EvenOp (V N) := V_comm (PiZ _) PiX
theorem Ph (s : ℝ) : EvenOp (h N s) := h_comm (PiZ _) PiX s

theorem far_site (hg : Site N i g) (hi : 2 < rd N (0-i)) :
    Commute g (Z N 0) ∧ Commute g (X N 1) := by
  rw [zero_sub,rd_neg] at hi
  have h (k : ℤ) (hk : k.natAbs ≤ 2) : ¬Int.ModEq N i k :=
    fun e => (not_le_of_gt hi) ((rd_le e).trans hk)
  rcases hg with rfl|rfl
  · exact ⟨B_test (h _ (by decide)) _,B_test (h _ (by decide)) _⟩
  · exact ⟨C_test (h _ (by decide)) _ _,C_test (h _ (by decide)) _ _⟩

theorem offV : Off 0 2 (V N) :=
  fun _ _ hg hi => V_comm (far_site hg hi).1 (far_site hg hi).2

theorem offh (s : ℝ) : Off 0 2 (h N s) :=
  fun _ _ hg hi => h_comm (far_site hg hi).1 (far_site hg hi).2 s

theorem offr (s : ℝ) : Off 0 2 (r N s 0 * parityOp N) := by
  intro i g hg hi
  have t : Commute g (a N s 0) := (p_comm (far_site hg hi).1).add_right
    ((Commute.one_right _).smul_right _)
  have e : g * B N (0+1) = -(B N (0+1)*g) := by
    rcases hg with rfl|rfl
    · rw [zero_sub,rd_neg] at hi
      exact BB (fun h => by have := rd_le h; omega)
    · exact CB ..
  have u : g*r N s 0 = -(r N s 0*g) := by
    rw [r,← mul_assoc,t.eq,mul_assoc,e,mul_neg,mul_assoc]
  exact comm_two u hg.anti

/-- Center a projection to halve its operator norm. -/
theorem centered {A : Type*} [CStarAlgebra A] {p : A} (hp : IsStarProjection p) :
    ‖p - (1/2:ℝ) • (1:A)‖ ≤ 1/2 := by
  have e : star (p - (1/2:ℝ) • (1:A)) * (p - (1/2:ℝ) • (1:A)) =
      (1/4:ℝ) • (1:A) := by
    rw [star_sub, ps hp,star_smul,star_trivial,star_one,sub_mul,mul_sub,
      mul_sub,pm hp,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
      mul_smul_comm,mul_one]
    module
  have b := congrArg norm e
  rw [CStarRing.norm_star_mul_self,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)] at b
  nlinarith [pn (IsStarProjection.one A)]

theorem nV : ‖V N‖ ≤ 3/2 := by
  rw [V,add_sub_assoc]
  exact (norm_add_le ..).trans ((add_le_add (pn ((p N).proj 0).one_sub)
    (centered ((q N).proj 1).one_sub)).trans_eq (by norm_num))

theorem nh0 : ‖h N 0‖ ≤ 1 := by
  rw [h_0]
  exact (normL (pn ((p N).proj 0).one_sub) _).trans (pn ((q N).proj 1).one_sub)

theorem nh_diff (hs : s ∈ Icc 0 1) : ‖h N s - h N 0‖ ≤ 3*s := by
  rw [h_form,add_assoc,add_sub_cancel_left]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,norm_one,Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg hs.1,
    abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (nV (N := N)) hs.1,hs.1,hs.2]

theorem nh (hs : s ∈ Icc 0 1) : ‖h N s‖ ≤ 4 := by
  have q := norm_add_le (h N s-h N 0) (h N 0)
  rw [sub_add_cancel] at q
  linarith [nh_diff (N := N) hs,nh0 (N := N),hs.2]

theorem nr (hs : s ∈ Icc 0 1) : ‖r N s 0‖ ≤ 2 := by
  rw [r]
  apply (normR _ (siteB _).norm).trans
  rw [a]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_one,Real.norm_eq_abs,abs_of_nonneg hs.1]
  linarith [pn ((p N).proj 0).one_sub,hs.2]

theorem hself (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (h N s) := by
  have g : IsSelfAdjoint (h N 0) := by
    rw [h_0]
    exact (((p N).proj 0).one_sub.mul ((q N).proj 1).one_sub (cmp hN)).isSelfAdjoint
  rw [h_form]
  exact (g.add ((IsSelfAdjoint.all s).smul Vself)).add
    ((IsSelfAdjoint.all _).smul (star_one (Register N)))

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Heisenberg evolution and sensitivity to a change in Hamiltonian -/

section Waves
variable {A : Type*} [CStarAlgebra A] {H K u x : A}

def wave (H : A) (t : ℝ) := NormedSpace.exp (t • (Complex.I • H))
def evolve (H : A) (t : ℝ) (x : A) := adj (star (wave H t)) x

@[simp] theorem wave_zero (H : A) : wave H 0 = 1 := by simp [wave,NormedSpace.exp_zero]
@[simp] theorem evolve_zero (H x : A) : evolve H 0 x = x := by simp [evolve]
theorem wave_star (h : IsSelfAdjoint H) (t : ℝ) : star (wave H t) = wave H (-t) := by
  rw [wave,NormedSpace.star_exp,star_smul,star_smul,star_trivial,h.star_eq,wave]
  simp

theorem wave_unit (h : IsSelfAdjoint H) (t : ℝ) : wave H t ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  show star _ = -_
  simp [star_smul,h.star_eq]

theorem wave_path (h : IsSelfAdjoint H) :
    Evolution (fun _ => H) (wave H) where
  init := wave_zero _
  sa _ := h
  unit := wave_unit h
  der t := by
    rw [← smul_mul_assoc]
    exact hasDerivAt_exp_smul_const' _ _

theorem wave_comm (h : Commute x H) (t : ℝ) : Commute x (wave H t) :=
  ((h.smul_right _).smul_right _).exp_right

theorem wave_adjoint_path (h : IsSelfAdjoint H) :
    Evolution (fun _ => -H) (fun t => star (wave H t)) := by
  simp_rw [wave_star h]
  exact (wave_path h).flip

theorem evolve_norm (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    ‖evolve H t x‖ = ‖x‖ := adj_norm (adj_star_mem (wave_unit h t)) _

theorem evolve_sa (hx : IsSelfAdjoint x) (H : A) (t : ℝ) :
    IsSelfAdjoint (evolve H t x) := adj_sa _ hx

theorem evolve_comm (hh : IsSelfAdjoint H) (h : Commute u H) (g : Commute u x)
    (t : ℝ) : Commute u (evolve H t x) := by
  rw [evolve,adj,star_star,wave_star hh]
  exact ((wave_comm h _).mul_right g).mul_right (wave_comm h _)

theorem evolve_deriv (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    HasDerivAt (fun v => evolve H v x) (Complex.I • br H (evolve H t x)) t := by
  have e := (wave_adjoint_path h).deriv_adj x t
  have q : br x (-H) = br H x := by unfold br;noncomm_ring
  rw [q,adj_br (adj_star_mem (wave_unit h _)),adj_fixed (adj_star_mem (wave_unit h _))
    (show Commute H (star (wave H t)) by rw [wave_star h]; exact wave_comm (.refl _) _)] at e
  exact e

theorem evolve_cont {ι : Type*} [TopologicalSpace ι] {f : ι → A} {t : ι → ℝ}
    (hf : Continuous f) (ht : Continuous t) (x : A) :
    Continuous fun i => evolve (f i) (t i) x := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have a : Continuous fun i => wave (f i) (t i) :=
    NormedSpace.exp_continuous.comp (ht.smul (continuous_const.smul hf))
  exact (a.star.star.mul continuous_const).mul a.star

theorem wave_map (φ : A ≃⋆ₐ[ℂ] A) (H : A) (t : ℝ) :
    φ (wave H t) = wave (φ H) t := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [wave,wave,NormedSpace.map_exp φ (StarAlgEquiv.isometry φ).continuous,
    ← Complex.coe_smul,map_smul,map_smul,Complex.coe_smul]

theorem evolve_map (φ : A ≃⋆ₐ[ℂ] A) (H x : A) (t : ℝ) :
    φ (evolve H t x) = evolve (φ H) t (φ x) := by
  simp only [evolve,adj,map_mul,map_star,wave_map]

def innerAut (hu : u ∈ unitary A) : A ≃⋆ₐ[ℂ] A :=
  Unitary.conjStarAlgAut ℂ _ (⟨star u,adj_star_mem hu⟩ : unitary A)

theorem innerAut_apply (hu : u ∈ unitary A) (x : A) :
    innerAut hu x = adj u x := by
  rw [innerAut,Unitary.conjStarAlgAut_apply]
  change star u * x * star (star u) = _
  rw [star_star,adj]

theorem adj_evolve (hu : u ∈ unitary A) (H x : A) (t : ℝ) :
    adj u (evolve H t x) = evolve (adj u H) t (adj u x) := by
  simp only [← innerAut_apply hu, evolve_map]

theorem evolve_diff_pos (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (x : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖evolve H t x - evolve K t x‖ ≤ 2*‖H-K‖*‖x‖*t := by
  let f (u : ℝ) := adj (wave K u) (evolve H u x)
  let d (u : ℝ) := adj (wave K u) (Complex.I • br (H-K) (evolve H u x))
  have a (u : ℝ) : HasDerivAt f (d u) u := by
    have z := (wave_path k).derivative (evolve_deriv h x u)
    rw [br_rev K (evolve H u x), ← smul_add, ← sub_eq_add_neg, ← br_sub'] at z
    exact z
  have b (u : ℝ) (_ : u ∈ Icc 0 t) : ‖d u‖ ≤ 2*‖H-K‖*‖x‖ := by
    dsimp only [d]
    rw [adj_norm (wave_unit k _),norm_smul,Complex.norm_I,one_mul]
    exact (br_norm ..).trans_eq (by rw [evolve_norm h])
  have z := deriv_norm_bound a b ht
  dsimp only [f] at z
  rw [wave_zero,evolve_zero,adj_id,sub_zero] at z
  rw [← adj_norm (wave_unit k t),adj_sub,show evolve K t x = adj (star (wave K t)) x from rfl,
    adj_cancel (wave_unit k t)]
  exact z

theorem evolve_diff (h : IsSelfAdjoint H) (k : IsSelfAdjoint K) (x : A) (t : ℝ) :
    ‖evolve H t x - evolve K t x‖ ≤ 2*‖H-K‖*‖x‖*|t| := by
  rcases le_total 0 t with a|a
  · rw [abs_of_nonneg a]; exact evolve_diff_pos h k x a
  · have v := evolve_diff_pos h.neg k.neg x (neg_nonneg.mpr a)
    have w (H : A) : evolve (-H) (-t) x = evolve H t x := by simp [evolve,wave]
    rw [w,w,neg_sub_neg,norm_sub_rev K H] at v
    rwa [abs_of_nonpos a]

end Waves

end
end Theory.KitaevStrict
