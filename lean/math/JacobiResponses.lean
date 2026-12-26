import math.JacobiDynamics

/-!
# The last scalar test can be necessary

Count only insertions of the Jacobi observable. Time delays can occur
anywhere, for arbitrarily long times, at no cost. Even with this additional
freedom the first differing diagonal and edge cannot be seen sooner than
in the ordinary moment problem.
-/

namespace Theory.JacobiMoments
noncomputable section
open CyclicDictionary
open scoped InnerProductSpace

variable {n k : ℕ} {a b c d E F : ℕ → ℝ}

def order : List Label → ℕ
  | [] => 0
  | .inl _ :: w => order w
  | .inr _ :: w => order w + 1

theorem order_length (w : List Label) : order w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => cases i <;> simp only [order,List.length_cons] <;> omega

theorem order_letters (j : ℕ) : order (letters j) = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [letters,List.replicate_succ,order] at ih ⊢; exact ih

theorem order_append (v w : List Label) : order (v ++ w) = order v + order w := by
  induction v with
  | nil => simp [order]
  | cons i v ih => cases i <;> simp only [List.cons_append,order,ih]; omega

def dagger (v : List Label) := v.reverse.map (Sum.map Neg.neg id : Label → Label)

theorem order_dagger (v : List Label) : order (dagger v) = order v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    cases i <;> simp [dagger,order_append,order] at ih ⊢ <;> exact ih

theorem double_dagger (v : List Label) : dagger (dagger v) = v := by
  have e : (Sum.map Neg.neg id : Label → Label) ∘ Sum.map Neg.neg id = id := by
    funext x
    cases x <;> simp
  simp [dagger,← List.map_reverse,e]

theorem cut (v : List Label) (lt : k < order v) :
    ∃ l r : List Label, v = l ++ .inr () :: r ∧ order l = k := by
  induction v generalizing k with
  | nil => simp [order] at lt
  | cons i v ih =>
    rcases i with t|⟨⟩
    · obtain ⟨l,r,h,e⟩ := ih lt
      exact ⟨.inl t :: l,r,by rw [h,List.cons_append],e⟩
    cases k with
    | zero => exact ⟨[],v,rfl,rfl⟩
    | succ k =>
      obtain ⟨l,r,h,e⟩ := ih (Nat.lt_of_succ_lt_succ lt)
      exact ⟨.inr () :: l,r,by rw [h,List.cons_append],congrArg Nat.succ e⟩

theorem reach (n : ℕ) (E a b : ℕ → ℝ) (v : List Label) :
    Supported (excited n E a b v) (order v) := by
  induction v with
  | nil => exact support n a b 0
  | cons i v ih =>
    rcases i with t|_
    · intro j hj
      change evolve E t (excited n E a b v) j = 0
      rw [evolve_apply,ih j hj,mul_zero]
    exact ih.step a b

theorem same_vector (h : Prefix a b c d k) (f : ∀ i, i ≤ k → E i = F i)
    (n : ℕ) (v : List Label) (le : order v ≤ k) :
    excited n E a b v = excited n F c d v := by
  induction v with
  | nil =>
    exact (show excited n E a b [] = vac n from rfl).trans
      (show excited n F c d [] = vac n from rfl).symm
  | cons i v ih =>
    rcases i with t|_
    · change evolve E t (excited n E a b v) = evolve F t (excited n F c d v)
      rw [← ih le]
      ext j
      rw [evolve_apply,evolve_apply]
      by_cases hj : j.val ≤ k
      · rw [f _ hj]
      rw [reach n E a b v j (by change order v ≤ k at le; omega),mul_zero,mul_zero]
    change step a b (excited n E a b v) = step c d (excited n F c d v)
    change order v + 1 ≤ k at le
    rw [← ih (by omega)]
    have g : Prefix a b c d (order v) := fun j lt => h j (by omega)
    ext i
    exact g.same (reach n E a b v) i (fun _ => (h _ le).1) (fun _ => (h _ le).2)

theorem divide (E a : ℕ → ℝ) (hb : Positive b n) (v w : List Label) :
    datum n E a b (v ++ w) =
    ⟪excited n E a b (dagger v),excited n E a b w⟫_ℂ := by
  have e := gram (Ω := vac n) (regular E a hb).paired (dagger v) w
  change _ = datum n E a b (dagger (dagger v) ++ w) at e
  rw [double_dagger] at e
  exact e.symm

theorem short (h : Prefix a b c d k) (f : ∀ i, i ≤ k → E i = F i)
    (hb : Positive b n) (hd : Positive d n) (v : List Label) (le : order v ≤ 2*k) :
    datum n E a b v = datum n F c d v := by
  by_cases small : order v ≤ k
  · exact congrArg (inner ℂ (vac n)) (same_vector h f n v small)
  obtain ⟨l,r,rfl,e⟩ := cut v (lt_of_not_ge small)
  rw [order_append,e] at le
  rw [divide E a hb,divide F c hd,same_vector h f n _ (by rw [order_dagger,e]),
    same_vector h f n _ (by omega)]

theorem odd_short (h : Prefix a b c d k) (ha : a k = c k) (f : ∀ i, i ≤ k → E i = F i)
    (hb : Positive b n) (hd : Positive d n) (v : List Label) (le : order v ≤ 2*k+1) :
    datum n E a b v = datum n F c d v := by
  by_cases small : order v ≤ 2*k
  · exact short h f hb hd v small
  obtain ⟨l,r,rfl,e⟩ := cut v (show k < order v by omega)
  rw [order_append,e,order] at le
  rw [divide E a hb,divide F c hd]
  change ⟪excited n E a b (dagger l),step a b (excited n E a b r)⟫_ℂ =
    ⟪excited n F c d (dagger l),step c d (excited n F c d r)⟫_ℂ
  rw [← same_vector h f n _ (by rw [order_dagger,e]),← same_vector h f n _ (by omega),
    PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : k < i.val
  · simp [reach n E a b (dagger l) i (by rw [order_dagger,e]; exact hi)]
  have s : Supported (excited n E a b r) k := fun i hi => reach n E a b r i (by omega)
  rw [h.same s i (fun _ => ha) (by omega)]


/-- Agreement for all time delays up to the specified number of observable
insertions, without any restriction on the total length of the word. -/
def Through (n : ℕ) (E a b F c d : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ v, order v ≤ m → datum n E a b v = datum n F c d v

theorem Through.moments {m : ℕ} (h : Through n E a b F c d m) :
    ∀ j, j ≤ m → moment n a b j = moment n c d j := by
  intro j hj
  rw [← data_moment n E,← data_moment n F]
  exact h _ ((order_letters j).le.trans hj)

theorem through_even (hb : Positive b n) (hd : Positive d n) (hk : k ≤ n) :
    Through n E a b F c d (2*k) ↔ Prefix a b c d k ∧ ∀ j, j ≤ k → E j = F j := by
  refine ⟨fun h => ?_,fun p => short p.1 p.2 hb hd⟩
  have p := (identify hb hd hk).mp h.moments
  refine ⟨p,energies p hb hk (by simpa using irrational_sqrt_two :
    Irrational (Real.sqrt 2 / 1)) ?_⟩
  intro j hj
  have both (t : ℝ) : echo n E a b j t = echo n F c d j t := by
    rw [← data_echo E a hb,← data_echo F c hd]
    apply h
    rw [echoWord,order_append,order,order_letters]
    omega
  exact ⟨both _,both _⟩

theorem through_odd (hb : Positive b n) (hd : Positive d n) (hk : k ≤ n) :
    Through n E a b F c d (2*k+1) ↔ Coefficients k E a b F c d := by
  refine ⟨fun h => ?_,fun p => odd_short p.1 p.2.1 p.2.2 hb hd⟩
  obtain ⟨p,e⟩ := (identify_odd hb hd hk).mp h.moments
  have f := (through_even hb hd hk).mp (fun v le => h v (by omega))
  exact ⟨p,e,f.2⟩

def wall (n : ℕ) (r : ℝ) (i : ℕ) : ℝ := if i = n then r else 0

def levels (i : ℕ) : ℝ := i

theorem ground (n : ℕ) (t : ℝ) : evolve levels t (vac n) = vac n :=
  stationary (by simp [levels]) t n

theorem positive_levels (i : ℕ) (h : i ≠ 0) : 0 < levels i := by
  unfold levels
  exact_mod_cast Nat.pos_of_ne_zero h

theorem wall_prefix (n : ℕ) (r s : ℝ) (b : ℕ → ℝ) :
    Prefix (wall n r) b (wall n s) b n := by
  intro i hi
  simp [wall,hi.ne]

/-- Sharpness for a dimension d = n + 1 on each side. Changing the last
entry by r - s first appears at order 2d - 1. Even unrestricted time
delays do not lower that order. -/
theorem sharp (hb : Positive b n) (r s : ℝ) :
    Through n levels (wall n r) b levels (wall n s) b (2*n) ∧
    datum n levels (wall n r) b (letters (2*n+1)) -
      datum n levels (wall n s) b (letters (2*n+1)) =
        ↑(weight b n ^ 2 * (r-s)) := by
  have p := wall_prefix n r s b
  refine ⟨short p (fun _ _ => rfl) hb hb,?_⟩
  rw [data_moment,data_moment,odd p le_rfl]
  simp [wall]

/-- This obstruction already occurs in the vacuum and observable, for
every choice of the two source functionals. -/
theorem obstruction (hb : Positive b n) {r s : ℝ} (ne : r ≠ s)
    {S : Type*} (Z W : S → ℂ) :
    ¬ Duality (vac n) (vac n) (evolve levels) (evolve levels)
      (letter (wall n r) b) (letter (wall n s) b) Z W := by
  intro eq
  obtain ⟨T,u⟩ := eq.dictionary
  have h := (through_odd hb hb le_rfl (E := levels) (F := levels)
    (a := wall n r) (c := wall n s)).mp (fun v _ => u.responses v)
  exact ne (by simpa [wall] using h.2.1)

theorem sampled_sharp (n : ℕ) (s t : ℝ) :
    let b := fun _ : ℕ => (1 : ℝ)
    let d := Module.finrank ℂ (Space n)
    (∀ w : List (Bool × Bool ⊕ Unit), w.length < d + d - 1 →
      datum n levels (wall n 1) b (w.map (samples s t)) =
        datum n levels (wall n 0) b (w.map (samples s t))) ∧
    ∃ w : List (Bool × Bool ⊕ Unit), w.length = d + d - 1 ∧
      datum n levels (wall n 1) b (w.map (samples s t)) -
        datum n levels (wall n 0) b (w.map (samples s t)) = 1 := by
  intro b d
  have dim : d = n + 1 := by simp [d]
  have hb : Positive b n := fun _ _ => one_pos
  obtain ⟨same,diff⟩ := sharp hb 1 0
  constructor
  · intro w le
    apply same
    apply (order_length _).trans
    rw [List.length_map]
    omega
  refine ⟨List.replicate (2*n+1) (.inr ()),by rw [List.length_replicate]; omega,?_⟩
  simpa [samples,letters,b,weight] using diff

end
end Theory.JacobiMoments
