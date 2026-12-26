import Mathlib
import math.Irreducible

/-!
# Low-temperature order on the square lattice

Use the horizontal and vertical disagreement bonds of a spin configuration
with fixed plus boundary. All parity calculations are in ℤ/2. A minimal
subconfiguration that reverses the chosen spin is connected through
plaquettes. Counting these sets by an exploration avoids any convention
for resolving four-way crossings of domain walls.
-/
namespace Theory.Peierls
open Finset Real Filter Topology
noncomputable section

section Counting
variable {α : Type} [DecidableEq α]

/-- Every nonempty piece either meets the frontier or is linked to the
remainder. The definition permits several roots. -/
def Attached (N : α → Finset α) (A S : Finset α) :=
  ∀ R ⊆ S, R.Nonempty → (∃ x ∈ R, x ∈ A) ∨ ∃ y ∈ S, y ∉ R ∧ ∃ x ∈ R, x ∈ N y

theorem count (N : α → Finset α) (D : ℕ) (degree : ∀ x, (N x).card ≤ D)
    (k : ℕ) (A : Finset α) (n : ℕ) (F : Finset (Finset α))
    (budget : A.card + D*n ≤ k) (h : ∀ S ∈ F, S.card = n ∧ Attached N A S) :
    F.card ≤ 2^k := by
  classical
  induction k generalizing A n F with
  | zero =>
    have e : A = ∅ := card_eq_zero.mp (by omega)
    have sub : F ⊆ {∅} := by
      intro S hs
      apply mem_singleton.mpr
      by_contra ne
      rcases (h S hs).2 S (Subset.refl _) (nonempty_iff_ne_empty.mpr ne) with ⟨x,_,hx⟩|⟨x,hx,hn,_⟩
      · simp [e] at hx
      · exact hn hx
    simpa using card_le_card sub
  | succ k ih =>
    by_cases ha : A = ∅
    · have sub : F ⊆ {∅} := by
        intro S hs
        apply mem_singleton.mpr
        by_contra ne
        rcases (h S hs).2 S (Subset.refl _) (nonempty_iff_ne_empty.mpr ne) with ⟨x,_,hx⟩|⟨x,hx,hn,_⟩
        · simp [ha] at hx
        · exact hn hx
      exact (card_le_card sub).trans (by rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide))
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr ha
    let X := F.filter (fun S => a ∈ S)
    let Y := F.filter (fun S => a ∉ S)
    have ca := card_erase_add_one ha
    have cy : Y.card ≤ 2^k := by
      apply ih (A.erase a) n Y (by omega)
      intro S hs
      obtain ⟨hs,ne⟩ := mem_filter.mp hs
      refine ⟨(h S hs).1,fun R sub hr => ?_⟩
      rcases (h S hs).2 R sub hr with ⟨x,hx,here⟩|e
      · exact .inl ⟨x,hx,mem_erase.mpr ⟨fun e => ne (e ▸ sub hx),here⟩⟩
      · exact .inr e
    have cx : X.card ≤ 2^k := by
      rcases X.eq_empty_or_nonempty with he | ⟨S,hs⟩
      · simp [he]
      have hn : 0 < n := (h S (mem_filter.mp hs).1).1 ▸ card_pos.mpr ⟨a,(mem_filter.mp hs).2⟩
      let G := X.image (fun T => T.erase a)
      have inj : Set.InjOn (fun T => T.erase a) (X : Set (Finset α)) := by
        intro T ht U hu e
        have q := congrArg (insert a) e
        simpa [insert_erase (mem_filter.mp ht).2,insert_erase (mem_filter.mp hu).2] using q
      rw [← card_image_iff.mpr inj]
      apply ih (A.erase a ∪ N a) (n-1) G
      · have cd : D*n = D*(n-1)+D := by rw [← Nat.mul_succ,show (n-1).succ = n by omega]
        have cu := card_union_le (A.erase a) (N a)
        have dg := degree a
        omega
      intro T ht
      obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
      obtain ⟨hf,haU⟩ := mem_filter.mp hu
      refine ⟨by rw [card_erase_of_mem haU,(h U hf).1],fun R sub hr => ?_⟩
      rcases (h U hf).2 R (sub.trans (erase_subset _ _)) hr with ⟨x,hx,hA⟩|⟨y,hy,ny,x,hx,hN⟩
      · exact .inl ⟨x,hx,mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (sub hx)).1,hA⟩)⟩
      · by_cases e : y = a
        · exact .inl ⟨x,hx,mem_union_right _ (e ▸ hN)⟩
        · exact .inr ⟨y,mem_erase.mpr ⟨e,hy⟩,ny,x,hx,hN⟩
    rw [← card_filter_add_card_filter_not (s := F) (fun S => a ∈ S),pow_succ,mul_two]
    exact Nat.add_le_add cx cy

end Counting

abbrev Edge := ℕ × ℕ × Bool
abbrev Walls := Finset Edge
abbrev Bit := ZMod 2

def bit (S : Walls) (e : Edge) : Bit := if e ∈ S then 1 else 0
def h (S : Walls) (x y : ℕ) := bit S (x,y,false)
def v (S : Walls) (x y : ℕ) := bit S (x,y,true)
def spin (S : Walls) (x y : ℕ) := ∑ j ∈ range x, h S j y

def Closed (S : Walls) : Prop :=
  (∀ x, h S x 0 = 0) ∧ (∀ y, v S 0 y = 0) ∧
  ∀ x y, h S x y + v S (x+1) y = v S x y + h S x (y+1)

def box (n : ℕ) : Walls := range (n+1) ×ˢ (range (n+1) ×ˢ univ)

theorem right (S : Walls) (x y : ℕ) : spin S (x+1) y = spin S x y + h S x y :=
  sum_range_succ _ _

theorem up {S : Walls} (hs : Closed S) (x y : ℕ) :
    spin S x (y+1) = spin S x y + v S x y := by
  induction x with
  | zero => simp [spin,hs.2.1]
  | succ x ih =>
    rw [right,right,ih,add_assoc,← hs.2.2,add_assoc]

theorem bottom {S : Walls} (hs : Closed S) (x : ℕ) : spin S x 0 = 0 := by
  simp [spin,hs.1]

theorem outside {S : Walls} {n : ℕ} (hs : Closed S) (sub : S ⊆ box n)
    (x y : ℕ) (out : x = 0 ∨ y = 0 ∨ n < x ∨ n < y) : spin S x y = 0 := by
  rcases out with rfl|rfl|hx|hy
  · simp [spin]
  · exact bottom hs x
  · induction y with
    | zero => exact bottom hs x
    | succ y ih =>
      have e : (x,y,true) ∉ S := by
        intro a
        have b := sub a
        simp [box] at b
        omega
      rw [up hs,ih]
      simp [v,bit,e]
  · refine sum_eq_zero fun i _ => ?_
    have e : (i,y,false) ∉ S := by
      intro a
      have b := sub a
      simp [box] at b
      omega
    simp [h,bit,e]

variable {S R : Walls}

theorem bit_diff (sub : R ⊆ S) (e : Edge) : bit (S \ R) e = bit S e - bit R e := by
  by_cases b : e ∈ R
  · simp [bit,b,sub b]
  · simp [bit,b]

theorem subtract (hs : Closed S) (hr : Closed R) (sub : R ⊆ S) : Closed (S \ R) := by
  refine ⟨fun x => ?_,fun y => ?_,fun x y => ?_⟩
  · rw [h,bit_diff sub,show bit S _ = 0 from hs.1 x,show bit R _ = 0 from hr.1 x,sub_zero]
  · rw [v,bit_diff sub,show bit S _ = 0 from hs.2.1 y,show bit R _ = 0 from hr.2.1 y,sub_zero]
  · simp only [h,v,bit_diff sub]
    rw [sub_add_sub_comm, sub_add_sub_comm (bit S (x,y,true))]
    exact congrArg₂ (· - ·) (hs.2.2 x y) (hr.2.2 x y)

theorem spin_diff (sub : R ⊆ S) (a b : ℕ) :
    spin (S \ R) a b = spin S a b - spin R a b := by
  simp only [spin,h,bit_diff sub,sum_sub_distrib]

def adjacent (e : Edge) : Walls :=
  Icc (e.1-1) (e.1+1) ×ˢ (Icc (e.2.1-1) (e.2.1+1) ×ˢ univ)

theorem degree (e : Edge) : (adjacent e).card ≤ 18 := by
  simp only [adjacent,card_product,Nat.card_Icc,card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul (show e.1+1+1-(e.1-1) ≤ 3 by omega)
    (Nat.mul_le_mul (show e.2.1+1+1-(e.2.1-1) ≤ 3 by omega) le_rfl)

/-- If no bond of R shares a plaquette with the remainder, R separately
obeys the four-edge parity equations. -/
theorem component (hs : Closed S) (sub : R ⊆ S)
    (dis : ∀ y ∈ S, y ∉ R → ∀ x ∈ R, x ∉ adjacent y) : Closed R := by
  have van (e : Edge) (z : bit S e = 0) : bit R e = 0 := by
    have n : e ∉ R := fun h => by simp [bit,sub h] at z
    simp [bit,n]
  refine ⟨fun x => van _ (hs.1 x),fun y => van _ (hs.2.1 y),fun x y => ?_⟩
  let P := fun e : Edge => x ≤ e.1 ∧ e.1 ≤ x+1 ∧ y ≤ e.2.1 ∧ e.2.1 ≤ y+1
  have here (d : Bool) : P (x,y,d) := by simp [P]
  have east : P (x+1,y,true) := by simp [P]
  have north : P (x,y+1,false) := by simp [P]
  by_cases hit : ∃ e ∈ R, P e
  · obtain ⟨e,he,pe⟩ := hit
    have eq (z : Edge) (pz : P z) : bit R z = bit S z := by
      by_cases h : z ∈ S
      · have mem : z ∈ R := by
          by_contra nh
          apply dis z h nh e he
          unfold P at pe pz
          simp [adjacent]
          omega
        simp [bit,mem,h]
      · simp [bit,h,show z ∉ R from fun hz => h (sub hz)]
    unfold h v
    rw [eq _ (here false),eq _ east,eq _ (here true),eq _ north]
    exact hs.2.2 x y
  · have eq (z : Edge) (pz : P z) : bit R z = 0 := by
      have n : z ∉ R := fun hz => hit ⟨z,hz,pz⟩
      simp [bit,n]
    unfold h v
    rw [eq _ (here false),eq _ east,eq _ (here true),eq _ north]

def anchors (a b n : ℕ) := (Ico (a-n) a).image (fun i => (i,b,false))

theorem anchor_count (a b n : ℕ) : (anchors a b n).card ≤ n :=
  card_image_le.trans (by rw [Nat.card_Ico]; omega)

theorem anchor {a b : ℕ} (hs : Closed S) (bad : spin S a b ≠ 0) :
    ∃ e ∈ S, e ∈ anchors a b S.card := by
  by_contra! no
  have const (i : ℕ) (hi : i ∈ Icc (a-S.card) a) : spin S i b = spin S a b := by
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    have same (j : ℕ) (ij : i ≤ j) (ja : j ≤ a) : spin S j b = spin S i b := by
      induction j,ij using Nat.le_induction with
      | base => rfl
      | succ j ij ih =>
        have e : (j,b,false) ∉ S := fun hj =>
          no _ hj (mem_image.mpr ⟨j,mem_Ico.mpr ⟨lo.trans ij,ja⟩,rfl⟩)
        rw [right,ih (by omega)]
        simp [h,bit,e]
    exact (same a up le_rfl).symm
  have z : S.card < a := by
    by_contra! ha
    apply bad
    rw [← const 0 (mem_Icc.mpr ⟨by omega,by omega⟩)]
    simp [spin]
  have sub : Icc (a-S.card) a ⊆ S.image Prod.fst := by
    intro i hi
    by_contra nh
    have zero (j : ℕ) : spin S i j = 0 := by
      induction j with
      | zero => exact bottom hs i
      | succ j ih =>
        have ne : (i,j,true) ∉ S := fun e => nh (mem_image.mpr ⟨_,e,rfl⟩)
        rw [up hs,ih]
        simp [v,bit,ne]
    exact bad ((const i hi).symm.trans (zero b))
  have c := (card_le_card sub).trans card_image_le
  rw [Nat.card_Icc] at c
  omega

open Classical

def configs (n : ℕ) := (box n).powerset.filter Closed
def minus (n a b : ℕ) := (configs n).filter (fun S => spin S a b ≠ 0)
def contours (n a b : ℕ) := (minus n a b).filter (fun S =>
  Attached adjacent (anchors a b S.card) S)

theorem peel {n a b : ℕ} (bad : S ∈ minus n a b) :
    ∃ R ∈ contours n a b, R ⊆ S := by
  let F := (minus n a b).filter (· ⊆ S)
  have mem : S ∈ F := mem_filter.mpr ⟨bad,Subset.refl _⟩
  obtain ⟨T,ht,small⟩ := exists_min_image F card ⟨S,mem⟩
  obtain ⟨bt,ts⟩ := mem_filter.mp ht
  obtain ⟨ct,flip⟩ := mem_filter.mp bt
  obtain ⟨st,cl⟩ := mem_filter.mp ct
  have sub := mem_powerset.mp st
  have least (L : Walls) (lt : L ⊆ T) (valid : Closed L) (f : spin L a b ≠ 0) : L = T :=
    eq_of_subset_of_card_le lt (small L (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr (lt.trans sub),valid⟩,f⟩,lt.trans ts⟩))
  refine ⟨T,mem_filter.mpr ⟨bt,?_⟩,ts⟩
  intro R rt hr
  by_cases join : ∃ y ∈ T, y ∉ R ∧ ∃ x ∈ R, x ∈ adjacent y
  · exact .inr join
  left
  push Not at join
  have cr := component cl rt join
  by_cases hit : spin R a b = 0
  · have e := least (T \ R) sdiff_subset (subtract cl cr rt)
      (by rw [spin_diff rt,hit,sub_zero]; exact flip)
    obtain ⟨x,hx⟩ := hr
    have hy : x ∈ T \ R := e.symm ▸ rt hx
    exact False.elim ((mem_sdiff.mp hy).2 hx)
  · rw [least R rt cr hit]
    exact anchor cl flip

theorem number (n a b k : ℕ) :
    ((contours n a b).filter (fun S => S.card = k)).card ≤ 2^(19*k) := by
  refine count adjacent 18 degree _ (anchors a b k) k _ ?_ ?_
  · have := anchor_count a b k
    omega
  · intro S hs
    obtain ⟨m,e⟩ := mem_filter.mp hs
    exact ⟨e,by rw [← e]; exact (mem_filter.mp m).2⟩

theorem size {n a b : ℕ} (hs : S ∈ contours n a b) :
    S.card ∈ Ico 1 ((box n).card + 1) := by
  obtain ⟨cs,flip⟩ := mem_filter.mp (mem_filter.mp hs).1
  obtain ⟨sub,cl⟩ := mem_filter.mp cs
  obtain ⟨x,hx,_⟩ := anchor cl flip
  exact mem_Ico.mpr ⟨card_pos.mpr ⟨x,hx⟩,Nat.lt_succ_of_le (card_le_card (mem_powerset.mp sub))⟩

def partition (n : ℕ) (q : ℝ) := ∑ S ∈ configs n, q^S.card
def down (n a b : ℕ) (q : ℝ) := ∑ S ∈ minus n a b, q^S.card

theorem positive (n : ℕ) {q : ℝ} (hq : 0 < q) : 0 < partition n q := by
  have e : (∅ : Walls) ∈ configs n := by simp [configs,Closed,h,v,bit]
  exact sum_pos (fun S _ => pow_pos hq S.card) ⟨_,e⟩

theorem cost {n : ℕ} {q : ℝ} (hq : 0 < q) (hr : Closed R) :
    ∑ S ∈ configs n with R ⊆ S, q^S.card ≤ q^R.card * partition n q := by
  let F := (configs n).filter (fun S => R ⊆ S)
  let remove := fun S : Walls => S \ R
  have sub : F.image remove ⊆ configs n := by
    intro S hs
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨ct,rt⟩ := mem_filter.mp ht
    obtain ⟨st,cl⟩ := mem_filter.mp ct
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp st)),subtract cl hr rt⟩
  have inj : Set.InjOn remove (F : Set Walls) := by
    intro X hx Y hy e
    have z := congrArg (fun T => R ∪ T) e
    exact (union_sdiff_of_subset (mem_filter.mp hx).2).symm.trans
      (z.trans (union_sdiff_of_subset (mem_filter.mp hy).2))
  calc
    _ = q^R.card * ∑ T ∈ F.image remove, q^T.card := by
      rw [sum_image inj,mul_sum]
      refine sum_congr rfl fun S hs => ?_
      rw [← pow_add,show (remove S).card = _ from card_sdiff_of_subset (mem_filter.mp hs).2,
        Nat.add_sub_of_le (card_le_card (mem_filter.mp hs).2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity) (by positivity)

theorem dilute (n a b : ℕ) {q : ℝ} (hq : 0 < q) (small : (2:ℝ)^19*q ≤ 1/4) :
    down n a b q ≤ (1/3) * partition n q := by
  let F := contours n a b
  have union : down n a b q ≤ ∑ R ∈ F, ∑ S ∈ configs n with R ⊆ S, q^S.card := by
    simp only [sum_filter]
    rw [sum_comm]
    unfold down minus
    simp only [sum_filter]
    refine sum_le_sum fun S hs => ?_
    split_ifs with hit
    · obtain ⟨R,hr,sub⟩ := peel (mem_filter.mpr ⟨hs,hit⟩)
      exact le_trans (by rw [ite_eq_left sub]) (single_le_sum
        (f := fun r => if r ⊆ S then q^S.card else 0)
        (fun r _ => by split <;> positivity) hr)
    · exact sum_nonneg fun r _ => by split <;> positivity
  have mass : ∑ R ∈ F, q^R.card ≤ 1/3 := by
    rw [← sum_fiberwise_of_maps_to (g := card) (t := Ico 1 ((box n).card + 1))
      (fun _ h => size h)]
    refine le_trans (b := ∑ k ∈ Ico 1 ((box n).card+1), (1/4:ℝ)^k)
      (sum_le_sum fun k _ => ?_) ?_
    · let G := F.filter (fun R => R.card = k)
      have e : (G.card : ℝ) ≤ (2:ℝ)^(19*k) := by exact_mod_cast number n a b k
      calc
        _ = ∑ _R ∈ G, q^k := sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
        _ = G.card * q^k := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 2^(19*k) * q^k := mul_le_mul_of_nonneg_right e (by positivity)
        _ ≤ _ := by rw [pow_mul,← mul_pow]; exact pow_le_pow_left₀ (by positivity) small _
    · exact (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).trans
        (by norm_num)
  refine union.trans ?_
  have e := sum_le_sum (s := F) fun R hr => cost (n := n) hq
    (show Closed R from (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).2)
  rw [← sum_mul] at e
  exact e.trans (mul_le_mul_of_nonneg_right mass (positive _ hq).le)

/-- The energy above the all-plus state is 2J per disagreement bond. -/
def magnetization (n a b : ℕ) (β J : ℝ) :=
  let q := exp (-(2*β*J))
  1 - 2 * (down n a b q / partition n q)

theorem uniform {J : ℝ} (hj : 0 < J) :
    ∀ᶠ β in atTop, ∀ n a b, 1/3 ≤ magnetization n a b β J := by
  have e : Tendsto (fun β : ℝ => 2*β*J) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_mul_const hj
  have van := (Real.tendsto_exp_neg_atTop_nhds_zero.comp e).const_mul ((2:ℝ)^19)
  rw [mul_zero] at van
  filter_upwards [van.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with β hβ
  intro n a b
  let q := exp (-(2*β*J))
  have hq := exp_pos (-(2*β*J))
  have bnd := (div_le_iff₀ (positive n hq)).mpr (dilute n a b hq hβ)
  unfold magnetization
  linarith only [bnd]

end
end Theory.Peierls
