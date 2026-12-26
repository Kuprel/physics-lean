import math.ErasureMask

/-! # Failure probability of masked codes -/

namespace Theory.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]
variable {L : Type} [Fintype L] [DecidableEq L] [DecidableEq K]
open Complex

open scoped Classical

def bad (f : K × L → N → Q) (s : N → Bool) : ℝ := if Good f s then 0 else 1

def risk (p : ℝ) (f : K × L → N → Q) := mean p (bad f)

variable {p : ℝ}

omit [DecidableEq N] in
theorem law_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (s : N → Bool) : 0 ≤ law p s := by
  exact Finset.prod_nonneg fun i _ => by unfold bern; split; exact hp.1; exact sub_nonneg.mpr hp.2

theorem mean_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {f g : (N → Bool) → ℝ}
    (h : ∀ s, f s ≤ g s) : mean p f ≤ mean p g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (law_nonneg hp s)

theorem mean_add (p : ℝ) (f g : (N → Bool) → ℝ) :
    mean p (fun s => f s + g s) = mean p f + mean p g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_const (p a : ℝ) : mean (N := N) p (fun _ => a) = a := by
  rw [mean,← Finset.sum_mul,total,one_mul]

omit [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L] [DecidableEq Q]
    [Fintype Q] in
theorem risk_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (f : K × L → N → Q) : 0 ≤ risk p f :=
  Finset.sum_nonneg fun s _ => mul_nonneg (law_nonneg hp s)
    (by unfold bad; split <;> norm_num)

theorem realize [Nonempty K] [Nonempty L] (f : K × L → N → Q) (h : risk p f < 1) :
    ∃ c : Code Q, c.size = Fintype.card K ∧ c.uses = Fintype.card N ∧ c.error p = risk p f := by
  have hi : Function.Injective f := by
    by_contra hn
    have he (s) : bad f s = 1 := ite_eq_right fun hs => hn (fun _ _ e => hs.1 (congrArg (cut s false) e))
    have hh : risk p f = 1 := by
      rw [risk,show bad f = fun _ => 1 from funext he,mean_const]
    exact h.ne hh
  have hh (s) : ∃ r : Read K Unit Q s,
      r.loss (encoded f) = bad f s * Fintype.card K := by
    unfold bad
    split_ifs with hs
    · rw [zero_mul]
      exact good_read hs
    · rw [one_mul]
      exact failure (masked_iso hi) s
  choose r hr using hh
  let c : Code Q := ⟨N,K,Unit,encoded f,masked_iso hi,r⟩
  refine ⟨c,rfl,rfl,?_⟩
  have hp' : (Fintype.card K : ℝ) ≠ 0 := by positivity
  exact Finset.sum_congr rfl fun s _ => congrArg (law p s * ·)
    (show (r s).loss (encoded f) / Fintype.card K = bad f s by rw [hr,mul_div_cancel_right₀ _ hp'])

/- Cartesian products allow independent prime alphabets for a
composite physical dimension. -/
variable {A B X T : Type}

def parallel (e : Q × T ≃ X) (f : K × L → N → Q) (g : A × B → N → T)
    (z : (K × A) × (L × B)) (i : N) := e (f (z.1.1,z.2.1) i,g (z.1.2,z.2.2) i)

omit [DecidableEq N] [Fintype N] [Fintype Q] [DecidableEq Q] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] in
theorem parallel_good (e : Q × T ≃ X) {f : K × L → N → Q} {g : A × B → N → T}
    {s : N → Bool} (hf : Good f s) (hg : Good g s) : Good (parallel e f g) s := by
  obtain ⟨hi,π,u,hu⟩ := hf
  obtain ⟨hj,σ,v,hv⟩ := hg
  constructor
  · rintro ⟨⟨k,a⟩,l,b⟩ ⟨⟨k',a'⟩,l',b'⟩ he
    have h₁ : (k,l) = (k',l') :=
      hi (funext fun x => congrArg Prod.fst (e.injective (congrFun he x)))
    have h₂ : (a,b) = (a',b') :=
      hj (funext fun x => congrArg Prod.snd (e.injective (congrFun he x)))
    grind
  · refine ⟨fun w => Equiv.prodCongr (π w.1) (σ w.2),
      fun z i => e (u z.1 i, v z.2 i),?_⟩
    intro w z
    funext i
    dsimp only
    rw [← hu w.1 z.1,← hv w.2 z.2]
    rfl

omit [Fintype Q] [DecidableEq Q] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] in
theorem parallel_risk (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Q × T ≃ X)
    (f : K × L → N → Q) (g : A × B → N → T) :
    risk p (parallel e f g) ≤ risk p f + risk p g := by
  unfold risk
  rw [← mean_add]
  apply mean_mono hp
  intro s
  unfold bad
  split_ifs <;> norm_num1
  all_goals first | linarith | solve_by_elim [parallel_good]

end
end Theory.Erasure

/-!
# Counting kernels of random rectangular maps

Test a family of matrices over a finite field against a fixed nonzero
vector. Translation by one solution identifies all the fibers, giving
the exact probability of a zero output. A union bound then controls
failure of injectivity.
-/

namespace Theory.Erasure
noncomputable section
open Matrix
open scoped Classical
variable {A B C R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype R]

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num
theorem mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num

theorem fibers [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (hadd : ∀ x y, f (x+y) = f x + f y) (hs : Function.Surjective f) :
    (∑ x, mark (f x = 0)) = (Fintype.card A : ℝ) / Fintype.card B := by
  have he (b : B) : (∑ x, mark (f x = b)) = ∑ x, mark (f x = 0) := by
    obtain ⟨y,rfl⟩ := hs b
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => mark (f x = f y))]
    simp [hadd]
  have hv : ∑ b, ∑ x, mark (f x = b) = (Fintype.card A : ℝ) := by
    rw [Finset.sum_comm]
    simp [mark]
  simp_rw [he] at hv
  rw [eq_div_iff (by positivity),mul_comm]
  simpa using hv

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype A] [Fintype F] [DecidableEq F] in
theorem onto_vector {v : B → F} (hv : v ≠ 0) :
    Function.Surjective (fun M : Matrix A B F => M *ᵥ v) := by
  obtain ⟨b,hb⟩ : ∃ b, v b ≠ 0 := by by_contra! h; exact hv (funext h)
  intro w
  refine ⟨Matrix.of fun i j => if j = b then w i / v b else 0,?_⟩
  funext i
  simp [Matrix.mulVec,dotProduct,div_mul_cancel₀ _ hb]

omit [Fintype F] [DecidableEq F] in
theorem row_surjective (M : Matrix A B F)
    (hi : Function.Injective Mᵀ.mulVec) : Function.Surjective M.mulVec := by
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_range_mulVecLin,← rank_transpose,← finrank_range_mulVecLin]
  exact LinearMap.finrank_range_of_inj (show Function.Injective Mᵀ.mulVecLin from hi)

omit [Fintype F] [DecidableEq F] [Fintype A] in
theorem defect {M : Matrix A B F} (h : ¬Function.Injective M.mulVec) :
    ∃ v, v ≠ 0 ∧ M *ᵥ v = 0 := by
  change ¬Function.Injective M.mulVecLin at h
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨v,hv,hn⟩ := h
  exact ⟨v,hn,hv⟩

theorem kernel_bound [AddCommGroup R] [DecidableEq A] [DecidableEq B]
    (H : R → Matrix A B F) (ha : ∀ x y, H (x+y) = H x + H y)
    (hs : Function.Surjective H) :
    (∑ x, mark (¬ Function.Injective (H x).mulVec)) ≤
      (Fintype.card R : ℝ) * (Fintype.card F : ℝ)^Fintype.card B /
        (Fintype.card F : ℝ)^Fintype.card A := by
  let f (x : R) (v : B → F) := mark (v ≠ 0 ∧ H x *ᵥ v = 0)
  have he (x) : mark (¬ Function.Injective (H x).mulVec) ≤ ∑ v, f x v := by
    by_cases hi : Function.Injective (H x).mulVec
    · simp only [hi,not_true_eq_false,mark,ite_false]
      exact Finset.sum_nonneg fun v _ => mark_nonneg _
    obtain ⟨v,hn,hv⟩ := defect hi
    have h₁ : mark (¬ Function.Injective (H x).mulVec) ≤ f x v := by simp [f,mark,hi,hn,hv]
    exact h₁.trans (Finset.single_le_sum (f := f x) (fun i _ => mark_nonneg _) (Finset.mem_univ v))
  refine (Finset.sum_le_sum (fun x _ => he x)).trans ?_
  rw [Finset.sum_comm]
  have ht (v : B → F) : (∑ x, f x v) ≤ (Fintype.card R : ℝ) / Fintype.card (A → F) := by
    by_cases hn : v = 0
    · simp [f,mark,hn]; positivity
    have hg := fibers (fun x => H x *ᵥ v) (fun x y => by rw [ha,Matrix.add_mulVec])
      ((onto_vector hn).comp hs)
    simpa only [f,hn,true_and,ne_eq,not_false_eq_true] using hg.le
  refine (Finset.sum_le_sum (fun v _ => ht v)).trans ?_
  simp [div_eq_mul_inv]
  exact le_of_eq (by ring)

end
end Theory.Erasure
