import FromAxioms.ErasureRisk

/-!
# Random linear encoders over a finite field

Send M(k,l), where k is the message and l labels a coherent mask. The
surviving rows should be injective on all the columns. The erased rows
restricted to the mask columns should be surjective. Both are controlled
by the same kernel count.
-/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
open scoped Classical
variable {N K L F : Type} [Fintype N] [DecidableEq N] [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L] [Field F] [Fintype F] [DecidableEq F]

def linearWord (M : Matrix N (K ⊕ L) F) (v : (K → F) × (L → F)) :=
  M *ᵥ Sum.elim v.1 v.2

abbrev Section (s : N → Bool) (b : Bool) := {i // s i = b}

def survive (s : N → Bool) (M : Matrix N (K ⊕ L) F) :=
  M.submatrix (fun i : Section s false => i.val) id

def hidden (s : N → Bool) (M : Matrix N (K ⊕ L) F) :=
  M.submatrix (fun i : Section s true => i.val) Sum.inr

omit [Fintype F] [DecidableEq F] [DecidableEq K] [DecidableEq L] [DecidableEq N] in
theorem linear_good (s : N → Bool) (M : Matrix N (K ⊕ L) F)
    (ha : Function.Injective (survive s M).mulVec)
    (hb : Function.Injective (hidden s M)ᵀ.mulVec) :
    Good (linearWord M) s := by
  constructor
  · intro p q h
    have he : Sum.elim p.1 p.2 = Sum.elim q.1 q.2 := ha h
    exact Prod.ext (funext fun i => congrFun he (.inl i)) (funext fun j => congrFun he (.inr j))
  · let B := M.submatrix (fun i : Section s true => i.val) Sum.inl
    have hu (k : K → F) (l : L → F) :
        cut s true (linearWord M (k,l)) = B *ᵥ k + hidden s M *ᵥ l := by
      funext i
      simp [B,cut,linearWord,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hidden]
    choose z hz using fun k : K → F => row_surjective (hidden s M) hb (-(B *ᵥ k))
    refine ⟨fun k => Equiv.addRight (z k),fun l => (hidden s M) *ᵥ l,?_⟩
    intro k l
    rw [hu,Equiv.coe_addRight,Matrix.mulVec_add,hz]
    abel

omit [Fintype F] [DecidableEq F] [DecidableEq K] [Fintype K]
    [Fintype N] [DecidableEq N] in
private theorem onto_sub {A B : Type} {f : A → N} {g : B → K}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Surjective (fun M : Matrix N K F => M.submatrix f g) := by
  intro H
  refine ⟨Matrix.of fun i j => Function.extend f (fun a => Function.extend g (H a) 0 j) 0 i,?_⟩
  ext i j
  simp [hf.extend_apply,hg.extend_apply]

private theorem ratio {a b g : ℕ} (h : a + g ≤ b) {y x : ℝ} (hy : 0 ≤ y) (hx : 2 ≤ x) :
    y * x^a / x^b ≤ y / 2^g := by
  have hp : 0 < x := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx g)
      (by positivity : 0 ≤ x^a)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) h)) hy

def losses (s : N → Bool) := Fintype.card (Section s true)

omit [DecidableEq N] in
theorem left_count (s : N → Bool) :
    Fintype.card (Section s false) = Fintype.card N - losses s := by
  have e : Section s false ≃ {i // ¬s i = true} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  rw [Fintype.card_congr e,Fintype.card_subtype_compl]
  rfl

theorem linear_count {g : ℕ} (s : N → Bool)
    (hn : Fintype.card K + 2*Fintype.card L ≤ Fintype.card N)
    (hs : losses s + g ≤ Fintype.card L) :
    (∑ M : Matrix N (K ⊕ L) F, bad (linearWord M) s) ≤
      (Fintype.card (Matrix N (K ⊕ L) F) : ℝ) * (2/2^g) := by
  let E := Matrix N (K ⊕ L) F
  have hm (M : E) : bad (linearWord M) s ≤
      mark (¬Function.Injective (survive s M).mulVec) +
      mark (¬Function.Injective (hidden s M)ᵀ.mulVec) := by
    by_cases ha : Function.Injective (survive s M).mulVec
    · by_cases hb : Function.Injective (hidden s M)ᵀ.mulVec
      · simp [bad,mark,ha,hb,linear_good s M ha hb]
      · unfold bad; split <;> simp [mark,ha,hb]
    · have h : mark (¬Function.Injective (survive s M).mulVec) = 1 := by simp [mark,ha]
      rw [h]
      exact le_trans (by unfold bad; split <;> norm_num : bad (linearWord M) s ≤ 1)
        (le_add_of_nonneg_right (mark_nonneg _))
  have hq : (2:ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have h₁ : (∑ M : E, mark (¬Function.Injective (survive s M).mulVec)) ≤
      (Fintype.card E:ℝ)/2^g := by
    apply (kernel_bound (survive s) (fun _ _ => rfl)
      (onto_sub Subtype.val_injective Function.injective_id)).trans
    apply ratio _ (Nat.cast_nonneg _) hq
    rw [Fintype.card_sum,left_count]
    omega
  have h₂ : (∑ M : E, mark (¬Function.Injective (hidden s M)ᵀ.mulVec)) ≤
      (Fintype.card E:ℝ)/2^g := by
    have ho : Function.Surjective (fun M : E => (hidden s M)ᵀ) := by
      intro B
      obtain ⟨M,he⟩ := (show Function.Surjective (hidden (K := K) (L := L) (F := F) s)
        from onto_sub Subtype.val_injective Sum.inr_injective) Bᵀ
      exact ⟨M,by simpa using congrArg Matrix.transpose he⟩
    exact (kernel_bound _ (fun _ _ => rfl) ho).trans (ratio hs (Nat.cast_nonneg _) hq)
  refine (Finset.sum_le_sum fun M _ => hm M).trans ?_
  rw [Finset.sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by unfold E;ring)

def tail (N : Type) [Fintype N] [DecidableEq N] (p : ℝ) (r g : ℕ) :=
  mean p (fun s : N → Bool => mark (r < losses s + g))

/-- Average over the matrices only after choosing all the decoding
tests. One matrix then works for the entire distribution of flags. -/
theorem choose_linear {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (g : ℕ)
    (hn : Fintype.card K + 2*Fintype.card L ≤ Fintype.card N) :
    ∃ M : Matrix N (K ⊕ L) F, risk p (linearWord M) ≤
      tail N p (Fintype.card L) g + 2 / 2^g := by
  let E := Matrix N (K ⊕ L) F
  let cost := fun s : N → Bool => mark (Fintype.card L < losses s + g) + 2/2^g
  have hc (s) : (∑ M : E, bad (linearWord M) s) ≤ ∑ _ : E, cost s := by
    by_cases h : losses s + g ≤ Fintype.card L
    · simpa [E,cost,mark,not_lt.mpr h] using linear_count (F := F) s hn h
    · refine Finset.sum_le_sum fun M _ => ?_
      have hb : bad (linearWord M) s ≤ 1 := by unfold bad; split <;> norm_num
      exact hb.trans (by simp [cost,mark,lt_of_not_ge h]; positivity)
  have he : (∑ M : E, risk p (linearWord M)) ≤ ∑ _ : E, mean p cost := by
    unfold risk mean
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun s _ => by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hc s) (law_nonneg hp s)
  obtain ⟨M,_,hM⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  use M
  unfold cost at hM
  rw [mean_add,mean_const] at hM
  exact hM

end
end FromAxioms.Erasure

/-! ## From prime alphabets to arbitrary finite alphabets -/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]
open scoped Classical

omit [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q] [Fintype K] in
private theorem rename {X L : Type} (e : X ≃ Q) (s : N → Bool) (f : K × L → N → X) :
    bad (fun z i => e (f z i)) s ≤ bad f s := by
  have h : Good f s → Good (fun z i => e (f z i)) s := by
    rintro ⟨hi,π,u,hu⟩
    refine ⟨fun a b h => hi (funext fun i => e.injective (congrFun h i)),
      π,fun l i => e (u l i),?_⟩
    intro k l
    exact funext fun i => congrArg e (congrFun (hu k l) i)
  unfold bad
  split_ifs <;> norm_num1
  all_goals grind

variable {p : ℝ}

theorem tail_nonneg (N : Type) [Fintype N] [DecidableEq N] (hp : p ∈ Set.Icc (0:ℝ) 1)
    (r g : ℕ) : 0 ≤ tail N p r g :=
  Finset.sum_nonneg fun s _ => mul_nonneg (law_nonneg hp s) (mark_nonneg _)

theorem alphabet (hp : p ∈ Set.Icc (0:ℝ) 1) (k r g : ℕ) (hn : k + 2*r ≤ Fintype.card N)
    (d : ℕ) (hd : 2 ≤ d) (Q : Type) [Fintype Q] (hq : Fintype.card Q = d) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (f : A × B → N → Q),
      Fintype.card A = d^k ∧ Fintype.card B = d^r ∧
      risk p f ≤ d * (tail N p r g + 2/2^g) := by
  have ht : 0 ≤ tail N p r g + 2/2^g := add_nonneg (tail_nonneg _ hp _ _) (by positivity)
  induction d using Nat.strong_induction_on generalizing Q with
  | h d ih =>
    by_cases h : Nat.Prime d
    · let : Fact (Nat.Prime d) := ⟨h⟩
      let e : ZMod d ≃ Q := Fintype.equivOfCardEq ((ZMod.card d).trans hq.symm)
      obtain ⟨M,hM⟩ := choose_linear (N := N) (K := Fin k) (L := Fin r) (F := ZMod d) hp g
        (by simpa using hn)
      rw [Fintype.card_fin] at hM
      refine ⟨_,_,inferInstance,inferInstance,fun z i => e (linearWord M z i),?_,?_,?_⟩
      · simp [ZMod.card]
      · simp [ZMod.card]
      · exact (mean_mono hp (fun s => rename e s (linearWord M))).trans
          (hM.trans (le_mul_of_one_le_left ht (by exact_mod_cast (show 1 ≤ d by omega))))
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hd).mp h
    have ha' : 2 ≤ a := by
      by_contra! h
      have ha₁ := Nat.mul_le_mul_right b (show a ≤ 1 by omega)
      rw [one_mul] at ha₁
      omega
    have hb' : 2 ≤ b := by
      by_contra! h
      have hb₁ := Nat.mul_le_mul_left a (show b ≤ 1 by omega)
      rw [mul_one] at hb₁
      omega
    obtain ⟨A,B,_,_,f,hf,hf',hf''⟩ := ih a ha ha' (Fin a) (Fintype.card_fin a)
    obtain ⟨C,D,_,_,u,hu,hu',hu''⟩ := ih b hb hb' (Fin b) (Fintype.card_fin b)
    let e : Fin a × Fin b ≃ Q := Fintype.equivOfCardEq (by simp [hq,hab])
    refine ⟨A × C,B × D,inferInstance,inferInstance,parallel e f u,?_,?_,?_⟩
    · rw [Fintype.card_prod,hf,hu,← mul_pow,hab]
    · rw [Fintype.card_prod,hf',hu',← mul_pow,hab]
    · apply (parallel_risk hp e f u).trans
      apply (add_le_add hf'' hu'').trans
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show a+b ≤ d by nlinarith)) ht


/-- Finite-length existence with a separate tail and rank-failure term. -/
theorem codes (hp : p ∈ Set.Icc (0:ℝ) 1) (k r g : ℕ) (hn : k + 2*r ≤ Fintype.card N)
    (hq : 2 ≤ Fintype.card Q)
    (he : Fintype.card Q * (tail N p r g + 2/2^g) < 1) :
    ∃ c : Code Q, c.size = (Fintype.card Q)^k ∧ c.uses = Fintype.card N ∧
      0 ≤ c.error p ∧ c.error p ≤ Fintype.card Q * (tail N p r g + 2/2^g) := by
  obtain ⟨A,B,_,_,f,hA,hB,hf⟩ := alphabet hp k r g hn _ hq Q rfl
  have : Nonempty A := Fintype.card_pos_iff.mp (by rw [hA]; exact pow_pos (by omega) _)
  have : Nonempty B := Fintype.card_pos_iff.mp (by rw [hB]; exact pow_pos (by omega) _)
  obtain ⟨c,h₁,h₂,h₃⟩ := realize f (hf.trans_lt he)
  exact ⟨c,h₁.trans hA,h₂,h₃.symm ▸ risk_nonneg hp f,h₃.symm ▸ hf⟩


end
end FromAxioms.Erasure
