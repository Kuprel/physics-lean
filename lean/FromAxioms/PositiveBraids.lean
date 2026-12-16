import FromAxioms.ExchangePhases

/-!
# Simple positive braids

Record an ordering of the strands by assigning each label its rank.
To pass between two orders with at most one crossing per pair, remove
adjacent inversions. Two possible first steps either commute or meet
after three steps by the Artin relation. This proves independence of
the sorting choices and allows intermediate orders to be inserted.
-/

namespace FromAxioms.PositiveBraids

open Equiv ExchangePhases
noncomputable section

abbrev Rank (n : ℕ) := Perm (Fin (n + 1))
variable {n : ℕ}

def step (i : Fin n) : Rank n := swap i.castSucc i.succ

def Down (p : Rank n) (i : Fin n) := p i.succ < p i.castSucc

@[simp] theorem twice (i : Fin n) : step i * step i = 1 := swap_mul_self _ _
@[simp] theorem inv_step (i : Fin n) : (step i)⁻¹ = step i := swap_inv _ _

theorem descent {p : Rank n} (hp : p ≠ 1) : ∃ i, Down p i := by
  by_contra! h
  apply hp
  have hm : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i =>
    lt_of_le_of_ne (not_lt.mp (h i)) (p.injective.ne Fin.castSucc_lt_succ.ne)
  exact Equiv.ext fun i => congrFun hm.eq_id i

/-- The only increasing pair reversed by an adjacent transposition. -/
theorem step_pair (i : Fin n) {a b : Fin (n+1)} (h : a < b) :
    step i a < step i b ∨ a = i.castSucc ∧ b = i.succ := by
  simp only [step, swap_apply_def]
  have h₁ := Fin.val_succ i
  have h₂ := Fin.val_castSucc i
  split_ifs <;> omega

private def inversions (p : Rank n) :=
  Finset.univ.filter fun ab : Fin (n+1) × Fin (n+1) => ab.1 < ab.2 ∧ p⁻¹ ab.2 < p⁻¹ ab.1

def size (p : Rank n) := (inversions p).card

theorem smaller {p : Rank n} {i : Fin n} (h : Down p i) :
    size (p * step i) < size p := by
  apply Finset.card_lt_card
  have sub : inversions (p * step i) ⊆ inversions p := by
    rintro ⟨a,b⟩
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and, mul_inv_rev, inv_step,
      Perm.mul_apply]
    rintro ⟨hab, hs⟩
    refine ⟨hab, ?_⟩
    by_contra! e
    rcases step_pair i (e.lt_of_ne (p⁻¹.injective.ne hab.ne)) with hlt|⟨ha,hb⟩
    · exact hs.not_ge hlt.le
    · unfold Down at h
      rw [← ha, ← hb] at h
      simp at h
      exact hab.not_ge h.le
  refine (Finset.ssubset_iff_of_subset sub).mpr ⟨(p i.succ, p i.castSucc), ?_⟩
  simp [inversions, step]
  exact ⟨h, fun _ => Fin.castSucc_lt_succ.le⟩

theorem distant {i j : Fin n} (h : i.val + 1 < j.val) :
    step i * step j = step j * step i ∧
    ∀ p : Rank n, (Down (p * step i) j ↔ Down p j) ∧ (Down (p * step j) i ↔ Down p i) := by
  have a : i.castSucc ≠ j.castSucc := by intro he; simp only [Fin.ext_iff, Fin.val_castSucc] at he; omega
  have b : i.castSucc ≠ j.succ := by intro he; simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at he; omega
  have c : i.succ ≠ j.castSucc := by intro he; simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at he; omega
  have d : i.succ ≠ j.succ := by intro he; simp only [Fin.ext_iff, Fin.val_succ] at he; omega
  constructor
  · apply Perm.Disjoint.commute
    apply Perm.disjoint_swap_swap
    simp [a,b,c,d,Fin.castSucc_lt_succ.ne]
  · intro p
    simp only [Down, step, Perm.mul_apply, swap_apply_of_ne_of_ne b.symm d.symm,
      swap_apply_of_ne_of_ne a.symm c.symm, swap_apply_of_ne_of_ne c d,
      swap_apply_of_ne_of_ne a b, iff_self, and_self]

theorem near {i j : Fin n} (h : i.val + 1 = j.val) :
    step i * step j * step i = step j * step i * step j ∧
    ∀ p : Rank n, Down p i → Down p j →
      Down (p * step i) j ∧ Down (p * step i * step j) i ∧
      Down (p * step j) i ∧ Down (p * step j * step i) j := by
  have e : j.castSucc = i.succ := Fin.ext h.symm
  have a : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have b : i.castSucc ≠ j.succ := by intro he; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at he; omega
  have c : i.succ ≠ j.succ := e ▸ (show j.castSucc ≠ j.succ from Fin.castSucc_lt_succ.ne)
  constructor
  · simp only [step, e]
    rw [swap_comm i.castSucc, swap_comm i.succ j.succ,
      swap_mul_swap_mul_swap c.symm b.symm, swap_comm j.succ i.succ, swap_comm i.succ i.castSucc,
      swap_mul_swap_mul_swap a b, swap_comm]
  · intro p
    simp only [Down, step, e, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne b.symm c.symm, swap_apply_of_ne_of_ne a b]
    exact fun u v => ⟨v.trans u, v, v.trans u, u⟩

theorem distant_crossing {i j : Fin n} (h : i.val + 1 < j.val) :
    crossing i * crossing j = crossing j * crossing i := by
  let b := FreeGroup.of (α := Fin n)
  have hm : b i * b j * (b j * b i)⁻¹ ∈ relations n :=
    ⟨i, j, Or.inr ⟨h, rfl⟩⟩
  have e := PresentedGroup.one_of_mem hm
  simp only [map_mul, map_inv, mul_inv_eq_one] at e
  exact e

/-- A simple braid crosses each inverted pair positively, once. -/
def simple (p : Rank n) : Braid (n+1) :=
  if h : p = 1 then 1 else
    let i := (descent h).choose
    simple (p * step i) * crossing i
termination_by size p
decreasing_by exact smaller (descent h).choose_spec

@[simp] theorem simple_one : simple (1 : Rank n) = 1 := by rw [simple, dif_pos rfl]

private theorem diamond (p : Rank n)
    (ih : ∀ q : Rank n, size q < size p → ∀ i, Down q i → simple q = simple (q * step i) * crossing i)
    {i j : Fin n} (hi : Down p i) (hj : Down p j) :
    simple (p * step i) * crossing i = simple (p * step j) * crossing j := by
  wlog hij : i < j generalizing i j
  · rcases eq_or_lt_of_le (le_of_not_gt hij) with rfl|hlt
    · rfl
    exact (this hj hi hlt).symm
  have a := smaller hi
  have b := smaller hj
  rcases (Nat.succ_le_of_lt hij).eq_or_lt with h|h
  · obtain ⟨u,v,w,z⟩ := (near h).2 p hi hj
    have e : p * step i * step j * step i = p * step j * step i * step j := by
      simpa only [mul_assoc] using congrArg (p * ·) (near h).1
    rw [ih _ a j u, ih _ ((smaller u).trans a) i v, ih _ b i w,
      ih _ ((smaller w).trans b) j z, e]
    simpa only [mul_assoc] using
      congrArg (simple (p * step j * step i * step j) * ·) (braid_relation h)
  · have e : p * step i * step j = p * step j * step i := by
      simpa only [mul_assoc] using congrArg (p * ·) (distant h).1
    rw [ih _ a j (((distant h).2 p).1.mpr hj), ih _ b i (((distant h).2 p).2.mpr hi), e,
      mul_assoc _ (crossing j), mul_assoc _ (crossing i), distant_crossing h]

theorem simple_step (p : Rank n) (i : Fin n) (hi : Down p i) :
    simple p = simple (p * step i) * crossing i := by
  induction p using (measure (size (n := n))).wf.induction generalizing i with
  | h p ih =>
    have hp : p ≠ 1 := by
      rintro rfl
      exact (Fin.castSucc_lt_succ (i := i)).not_gt hi
    rw [simple, dif_neg hp]
    exact diamond p ih (descent hp).choose_spec hi

theorem simple_crossing (i : Fin n) : simple (step i) = crossing i := by
  rw [simple_step _ i, twice, simple_one, one_mul]
  simp [Down, step]

/-- No pair changes its order twice when passing from `a` through `b` to `c`. -/
def Between (a b c : Rank n) : Prop :=
  ∀ i j, a i < a j → c i < c j → b i < b j

theorem between_step {p : Rank n} {i : Fin n} (h : Down p i) : Between 1 (step i) p := by
  intro a b hab hp
  rcases step_pair i hab with e|⟨ha,hb⟩
  · exact e
  · simp only [Perm.one_apply] at ha hb
    subst a b
    exact False.elim (hp.not_ge (le_of_lt h))

private theorem factor (q p : Rank n) (h : Between 1 q p) :
    simple p = simple (p * q⁻¹) * simple q := by
  induction q using (measure (size (n := n))).wf.induction generalizing p with
  | h q ih =>
    by_cases e : q = 1
    · simp [e]
    obtain ⟨i, hi⟩ := descent e
    have hp : Down p i := by
      by_contra! he
      have l : p i.castSucc < p i.succ := (not_lt.mp he).lt_of_ne
        (p.injective.ne Fin.castSucc_lt_succ.ne)
      exact (h _ _ Fin.castSucc_lt_succ l).not_ge (le_of_lt hi)
    have hb : Between 1 (q * step i) (p * step i) := by
      intro a b hab hp'
      change a < b at hab
      rcases step_pair i hab with hs|⟨rfl,rfl⟩
      · exact h _ _ hs hp'
      · simpa only [Perm.mul_apply, step, swap_apply_left, swap_apply_right] using
          (show q i.succ < q i.castSucc from hi)
    rw [simple_step p i hp, simple_step q i hi, ih _ (smaller hi) _ hb, mul_inv_rev, inv_step,
      ← mul_assoc, mul_assoc p, twice, mul_one, mul_assoc]

theorem insert_order {a b c : Rank n} (h : Between a b c) :
    simple (c * a⁻¹) = simple (c * b⁻¹) * simple (b * a⁻¹) := by
  have h' : Between 1 (b * a⁻¹) (c * a⁻¹) := by
    intro i j hij hc
    apply h _ _ _ hc
    simpa using (show i < j from hij)
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] using
    factor _ _ h'

variable {G : Type*} [Group G] {f : Rank n → G}

/-- Any geometric realization of simple crossings that allows a first
inversion to be removed obeys the defining relations of the Artin group. -/
theorem realize (id : f 1 = 1)
    (cut : ∀ p i, Down p i → f p = f (p * step i) * f (step i)) :
    ∃ φ : Braid (n+1) →* G, ∀ p : Rank n, φ (simple p) = f p := by
  have single (i : Fin n) : Down (step i) i := by simp [Down, step]
  have far {i j : Fin n} (h : i.val + 1 < j.val) :
      f (step i) * f (step j) = f (step j) * f (step i) := by
    let p := step i * step j
    have e : p * step i = step j := by
      unfold p
      rw [(distant h).1, mul_assoc, twice, mul_one]
    have g : p * step j = step i := by simp [p, mul_assoc]
    have hi : Down p i := ((distant h).2 _).2.mpr (single i)
    have hj : Down p j := by
      unfold p
      rw [(distant h).1]
      exact ((distant h).2 _).1.mpr (single j)
    simpa only [e,g] using (cut p j hj).symm.trans (cut p i hi)
  have close {i j : Fin n} (h : i.val + 1 = j.val) :
      f (step i) * f (step j) * f (step i) = f (step j) * f (step i) * f (step j) := by
    let p := step i * step j * step i
    have eq : p = step j * step i * step j := (near h).1
    have e : j.castSucc = i.succ := Fin.ext h.symm
    have a : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    have b : i.castSucc ≠ j.succ := by
      intro he
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at he
      omega
    have c : i.succ ≠ j.succ := e ▸ (show j.castSucc ≠ j.succ from Fin.castSucc_lt_succ.ne)
    have hi : Down p i := by
      simp only [Down, p, step, e, Perm.mul_apply, swap_apply_left, swap_apply_right,
        swap_apply_of_ne_of_ne b.symm c.symm, swap_apply_of_ne_of_ne a b]
      rw [← e]
      exact Fin.castSucc_lt_succ
    have hj : Down p j := by
      rw [eq]
      simp only [Down, step, e, Perm.mul_apply, swap_apply_left, swap_apply_right,
        swap_apply_of_ne_of_ne b.symm c.symm, swap_apply_of_ne_of_ne a b]
      exact Fin.castSucc_lt_succ
    obtain ⟨u,_,v,_⟩ := (near h).2 p hi hj
    have r := (cut p i hi).symm.trans (cut p j hj)
    rw [cut _ j u, cut _ i v] at r
    have eq₁ : p * step i * step j = step i := by simp [p, mul_assoc]
    have eq₂ : p * step j * step i = step j := by rw [eq]; simp [mul_assoc]
    rwa [eq₁, eq₂] at r
  let gen : Fin n → G := fun i => f (step i)
  have rel : ∀ w ∈ relations n, FreeGroup.lift gen w = 1 := by
    rintro _ ⟨i,j,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · simp [gen, close h]
    · simp [gen, far h]
  let φ : Braid (n+1) →* G := PresentedGroup.toGroup rel
  refine ⟨φ, fun p => ?_⟩
  induction p using (measure (size (n := n))).wf.induction with
  | h p ih =>
    by_cases e : p = 1
    · simp [e, id]
    obtain ⟨i,hi⟩ := descent e
    have hg : φ (crossing i) = f (step i) := PresentedGroup.toGroup.of rel
    rw [simple_step p i hi, map_mul, ih _ (smaller hi), hg, ← cut p i hi]

end
end FromAxioms.PositiveBraids
