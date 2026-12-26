import math.CyclicIsometry

/-!
# How many moments see a Jacobi coefficient?

A real tridiagonal observable acts on a chain of n + 1 complex amplitudes.
The vacuum occupies site zero. A step can change the site by at most one,
so the observable needs 2k + 1 insertions to see the diagonal at site k
and 2k + 2 to see the coupling to the next site. The first differences
below are exact, including the product of the intervening couplings.
-/

namespace Theory.JacobiMoments
noncomputable section
open Matrix
open scoped InnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

def vac (n : ℕ) : Space n := WithLp.toLp 2 (fun i => if i.val = 0 then 1 else 0)

def path (n : ℕ) (a b : ℕ → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => if i.val = j.val then a i.val
    else if i.val = j.val + 1 then b j.val
    else if j.val = i.val + 1 then b i.val else 0

variable {n k : ℕ} {a b c d : ℕ → ℝ}

theorem hermitian (n : ℕ) (a b : ℕ → ℝ) : (path n a b).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply,path]
  split_ifs with h <;> first | omega | simp_all

def step (a b : ℕ → ℝ) (x : Space n) : Space n :=
  (path n a b).toEuclideanLin x

theorem paired (a b : ℕ → ℝ) (x y : Space n) : ⟪step a b x,y⟫_ℂ = ⟪x,step a b y⟫_ℂ :=
  isSymmetric_toEuclideanLin_iff.mpr (hermitian n a b) x y

theorem entry (a b : ℕ → ℝ) (x : Space n) (i : Fin (n+1)) :
    step a b x i = ∑ j, path n a b i j * x j := rfl

def orbit (n : ℕ) (a b : ℕ → ℝ) : ℕ → Space n
  | 0 => vac n
  | m + 1 => step a b (orbit n a b m)

def moment (n : ℕ) (a b : ℕ → ℝ) (m : ℕ) := ⟪vac n,orbit n a b m⟫_ℂ

theorem split_moment (n : ℕ) (a b : ℕ → ℝ) (r s : ℕ) :
    moment n a b (r+s) = ⟪orbit n a b r,orbit n a b s⟫_ℂ := by
  induction r generalizing s with
  | zero => simp [moment,orbit]
  | succ r ih => rw [orbit,paired,← orbit,← ih,Nat.succ_add,Nat.add_succ]

def Supported (x : Space n) (k : ℕ) := ∀ i : Fin (n+1), k < i.val → x i = 0

theorem Supported.step {x : Space n} (h : Supported x k) (a b : ℕ → ℝ) :
    Supported (step a b x) (k+1) := by
  intro i hi
  rw [entry]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : k < j.val
  · rw [h j hj,mul_zero]
  simp only [path,ite_eq_right (show i.val ≠ j.val by omega),
    ite_eq_right (show i.val ≠ j.val + 1 by omega),ite_eq_right (show j.val ≠ i.val + 1 by omega),zero_mul]

theorem support (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) : Supported (orbit n a b k) k := by
  induction k with
  | zero => intro i hi; exact ite_eq_right hi.ne'
  | succ k ih => exact ih.step a b

def weight (b : ℕ → ℝ) (k : ℕ) := ∏ j ∈ Finset.range k, b j

theorem leading (a b : ℕ → ℝ) (i : Fin (n+1)) :
    orbit n a b i.val i = (weight b i.val : ℂ) := by
  suffices ∀ k, ∀ j : Fin (n+1), j.val = k → orbit n a b k j = (weight b k : ℂ) from
    this i.val i rfl
  intro k
  induction k with
  | zero => intro j hj; simp [orbit,vac,weight,show j = 0 from Fin.ext hj]
  | succ k ih =>
    intro j hj
    let l : Fin (n+1) := ⟨k,by omega⟩
    rw [orbit,entry,Finset.sum_eq_single l]
    · rw [ih l rfl]
      have e : path n a b j l = b k := by simp [path,l,hj]
      rw [e,weight,weight,Finset.prod_range_succ,Complex.ofReal_mul,mul_comm]
    · intro m _ hne
      have ne : m.val ≠ k := fun e => hne (Fin.ext e)
      by_cases hm : k < m.val
      · rw [support n a b k m hm,mul_zero]
      simp only [path,ite_eq_right (show j.val ≠ m.val by omega),
        ite_eq_right (show j.val ≠ m.val + 1 by omega),ite_eq_right (show m.val ≠ j.val + 1 by omega),zero_mul]
    · simp

def Prefix (a b c d : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ i, i < k → a i = c i ∧ b i = d i

theorem Prefix.same {x : Space n} (h : Prefix a b c d k) (hx : Supported x k)
    (i : Fin (n+1)) (ha : i.val = k → a k = c k) (hb : i.val = k+1 → b k = d k) :
    step a b x i = step c d x i := by
  rw [entry,entry]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : k < j.val
  · simp [hx j hj]
  congr 1
  simp only [path]
  split_ifs with e f g
  · rw [show a i.val = c i.val from (lt_or_eq_of_le (by omega : i.val ≤ k)).elim
      (fun hi => (h _ hi).1) (fun hi => hi.symm ▸ ha hi)]
  · rw [show b j.val = d j.val from (lt_or_eq_of_le (by omega : j.val ≤ k)).elim
      (fun lt => (h _ lt).2) (fun eq => eq.symm ▸ hb (by omega))]
  · rw [(h i.val (by omega)).2]
  · rfl

theorem Prefix.orbit_eq (h : Prefix a b c d k) (n : ℕ) :
    orbit n a b k = orbit n c d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have p : Prefix a b c d k := fun i hi => h i (by omega)
    rw [orbit,orbit,ih p]
    ext i
    exact p.same (support n c d k) i (fun _ => (h k (by omega)).1) (fun _ => (h k (by omega)).2)

theorem Prefix.moments (h : Prefix a b c d k) (n m : ℕ) (bound : m ≤ 2*k) :
    moment n a b m = moment n c d m := by
  have e (i : ℕ) (hi : i ≤ k) : orbit n a b i = orbit n c d i :=
    Prefix.orbit_eq (fun j hj => h j (by omega)) n
  rw [show m = m / 2 + (m - m / 2) by omega,split_moment,split_moment,e _ (by omega),e _ (by omega)]


theorem Prefix.weight_eq (h : Prefix a b c d k) : weight b k = weight d k :=
  Finset.prod_congr rfl (fun i hi => (h i (Finset.mem_range.mp hi)).2)

theorem Prefix.diagonal (h : Prefix a b c d k) {x : Space n} (hx : Supported x k)
    (i : Fin (n+1)) (hi : i.val = k) :
    step a b x i - step c d x i = (↑(a k) - ↑(c k)) * x i := by
  rw [entry,entry,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [path,hi,sub_mul]
  · intro j _ hne
    by_cases hj : k < j.val
    · simp [hx j hj]
    have lt : j.val < k := by omega
    simp [path,hi,lt.ne',show j.val ≠ k+1 by omega,(h _ lt).2]
  · simp

/-- The first dependence on the diagonal at k is linear. -/
theorem odd (h : Prefix a b c d k) (hk : k ≤ n) :
    moment n a b (2*k+1) - moment n c d (2*k+1) =
    ↑(weight b k ^ 2 * (a k - c k)) := by
  let i : Fin (n+1) := ⟨k,by omega⟩
  have hx := support n a b k
  have hx' : orbit n a b k i = ↑(weight b k) := leading a b i
  rw [show 2*k+1 = k+(k+1) by omega,split_moment,split_moment,orbit,orbit,← h.orbit_eq n,
    PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [← inner_sub_right,h.diagonal hx i rfl,hx']
    simp only [RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_sub]
    ring
  · intro j _ hne
    by_cases hj : k < j.val
    · simp [hx j hj]
    rw [h.same hx j (fun h => (hne (Fin.ext h)).elim) (by omega),sub_self]
  · simp

/-- The first dependence on the edge k → k + 1 is quadratic. -/
theorem even (h : Prefix a b c d k) (ha : a k = c k) (hk : k < n) :
    moment n a b (2*k+2) - moment n c d (2*k+2) =
    ↑(weight b k ^ 2 * (b k ^ 2 - d k ^ 2)) := by
  let i : Fin (n+1) := ⟨k+1,by omega⟩
  have x : orbit n a b (k+1) i = ↑(weight b (k+1)) := leading a b i
  have y : orbit n c d (k+1) i = ↑(weight d (k+1)) := leading c d i
  rw [show 2*k+2 = k+1+(k+1) by omega,split_moment,split_moment,PiLp.inner_apply,
    PiLp.inner_apply,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · have w (f : ℕ → ℝ) : weight f (k+1) = weight f k * f k := Finset.prod_range_succ _ _
    rw [x,y,w,w,← h.weight_eq]
    simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_sub]
    ring
  · intro j _ hne
    have e : orbit n a b (k+1) j = orbit n c d (k+1) j := by
      rw [orbit,orbit,← h.orbit_eq n]
      exact h.same (support n a b k) j (fun _ => ha) (fun h => (hne (Fin.ext h)).elim)
    rw [e,sub_self]
  · simp


def Positive (b : ℕ → ℝ) (n : ℕ) := ∀ i, i < n → 0 < b i

theorem Positive.weight_pos (hb : Positive b n) (hk : k ≤ n) : 0 < weight b k :=
  Finset.prod_pos fun i hi => hb i ((Finset.mem_range.mp hi).trans_le hk)

theorem total (a : ℕ → ℝ) (hb : Positive b n) :
    CyclicIsometry.Total (orbit n a b) := by
  intro x hx
  suffices ∀ m, ∀ i : Fin (n+1), i.val = m → x i = 0 by
    ext i
    exact this _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hi
    have e := hx m
    rw [PiLp.inner_apply,Finset.sum_eq_single i] at e
    · have l := leading a b i
      rw [hi] at l
      have p : (↑(weight b m) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hb.weight_pos (by omega)).ne'
      simpa [l,RCLike.inner_apply,p] using e
    · intro j _ hne
      have z : j.val ≠ m := fun eq => hne (Fin.ext (eq.trans hi.symm))
      rcases z.lt_or_gt with h|h
      · rw [ih _ h j rfl,inner_zero_right]
      rw [support n a b m j h,inner_zero_left]
    · simp

theorem recover_diagonal (hb : Positive b n) (hk : k ≤ n) (h : Prefix a b c d k)
    (e : moment n a b (2*k+1) = moment n c d (2*k+1)) : a k = c k := by
  have z := (odd h hk).symm.trans (sub_eq_zero.mpr e)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (Complex.ofReal_eq_zero.mp z)).resolve_left
    (pow_ne_zero _ (hb.weight_pos hk).ne'))

theorem recover_edge (hb : Positive b n) (hd : Positive d n) (hk : k < n)
    (h : Prefix a b c d k) (ha : a k = c k)
    (e : moment n a b (2*k+2) = moment n c d (2*k+2)) : b k = d k := by
  have z := (even h ha hk).symm.trans (sub_eq_zero.mpr e)
  have diff := (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp z)).resolve_left
    (pow_ne_zero _ (hb.weight_pos hk.le).ne')
  rw [sq_sub_sq] at diff
  exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left (add_pos (hb k hk) (hd k hk)).ne')

/-- A partial list of moments identifies exactly the same prefix of the
diagonal and the positive off-diagonal. No matrix diagonalization is required. -/
theorem identify (hb : Positive b n) (hd : Positive d n) (hk : k ≤ n) :
    (∀ j, j ≤ 2*k → moment n a b j = moment n c d j) ↔ Prefix a b c d k := by
  refine ⟨?_,fun h j => h.moments n j⟩
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro eq
    have p := ih (by omega) (fun j hj => eq j (by omega))
    have ha := recover_diagonal hb (by omega) p (eq _ (by omega))
    have e := recover_edge hb hd (by omega) p ha (eq _ (by omega))
    intro i hi
    rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with hi|rfl
    · exact p i hi
    exact ⟨ha,e⟩

theorem identify_odd (hb : Positive b n) (hd : Positive d n) (hk : k ≤ n) :
    (∀ j, j ≤ 2*k+1 → moment n a b j = moment n c d j) ↔
      Prefix a b c d k ∧ a k = c k := by
  constructor
  · intro eq
    have p := (identify hb hd hk).mp (fun j hj => eq j (by omega))
    exact ⟨p,recover_diagonal hb hk p (eq _ le_rfl)⟩
  rintro ⟨p,e⟩ j hj
  rcases Nat.lt_or_eq_of_le hj with l|rfl
  · exact p.moments n j (by omega)
  apply sub_eq_zero.mp
  rw [odd p hk,e,sub_self,mul_zero,Complex.ofReal_zero]

end
end Theory.JacobiMoments
