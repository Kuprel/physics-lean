import math.GaussianBlocks

/-!
# Clustering for Gaussian vacuum states

If the mixed two-point functions vanish at large separation then so
do all correlations between the two blocks after subtracting the
product of their expectations. No uniformity in the word length is
required.
-/
namespace Theory.FreeField
noncomputable section
open Filter Topology WightmanDomain
open scoped InnerProductSpace

variable {T : Type*} (B : T → T → ℂ)

private theorem stable (n m : ℕ) (l : List T) (h : l.length ≤ n) (k : l.length ≤ m) :
    pair B n l = pair B m l := by
  induction n generalizing l m with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]
    cases m <;> rfl
  | succ n ih =>
    cases l with
    | nil => cases m <;> rfl
    | cons i l =>
      cases m with
      | zero => simp at k
      | succ m =>
        rw [pair,pair]
        apply contract_congr
        intro s hs
        simp only [List.length_nil,List.length_cons,zero_add] at h k hs
        exact ih _ s (by omega) (by omega)

theorem wick_cons (i : T) (l : List T) :
    wick B (i::l) = contract B i (wick B) [] l := by
  rw [wick,List.length_cons,pair]
  exact contract_congr _ _ fun s hs => stable B _ _ s (by simpa using hs.le) le_rfl

private theorem zero_tail (i : T) (p r : List T)
    (zero : ∀ j ∈ r, B i j = 0) : contract B i (wick B) p r = 0 := by
  induction r generalizing p with
  | nil => rfl
  | cons j r ih =>
    rw [contract,zero j (by simp),zero_mul,zero_add]
    exact ih _ (fun k hk => zero k (by simp [hk]))

private theorem contract_split (i : T) (p l r : List T)
    (zero : ∀ j ∈ r, B i j = 0)
    (ih : ∀ s : List T, s.length < p.length + l.length → s.Sublist (p ++ l) →
      wick B (s ++ r) = wick B s * wick B r) :
    contract B i (wick B) p (l ++ r) = contract B i (wick B) p l * wick B r := by
  induction l generalizing p with
  | nil => rw [List.nil_append,zero_tail B i p r zero,contract,zero_mul]
  | cons j l step =>
    have sub : (p ++ l).Sublist (p ++ j :: l) :=
      (List.Sublist.cons j (List.Sublist.refl l)).append_left p
    rw [List.cons_append,contract,contract,← List.append_assoc,ih _ (by simp) sub,
      step (p++[j]),add_mul,mul_assoc]
    simpa [add_assoc,add_comm,add_left_comm] using ih

theorem wick_factor (l r : List T) (zero : ∀ i ∈ l, ∀ j ∈ r, B i j = 0) :
    wick B (l ++ r) = wick B l * wick B r := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil => rw [List.nil_append,show wick B [] = 1 from rfl,one_mul]
    | cons i l =>
      rw [List.cons_append,wick_cons,wick_cons B i l]
      apply contract_split B i [] l r (zero i (by simp))
      intro s hs sub
      simp only [List.length_nil,zero_add] at hs
      simp only [List.length_cons] at hn
      apply ih s.length (by omega) s _ rfl
      intro j hj
      exact zero j (List.mem_cons_of_mem _ (sub.subset hj))

variable {G H : Type*} [Group G] [MulAction G T] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

theorem gaussian_cluster (f : T → H) (a : ℕ → G)
    (unit : ∀ g : G, ∀ i j, ⟪f (g • i), f (g • j)⟫_ℂ = ⟪f i,f j⟫_ℂ)
    (cross : ∀ i j, Tendsto (fun n => ⟪f i,f (a n • j)⟫_ℂ) atTop (𝓝 0)) :
    WightmanDomain.Motion.Cluster (gaussian f) a := by
  intro l r
  let t (n : ℕ) : T ⊕ T → T := Sum.elim id (a n • ·)
  let A (n : ℕ) (i j : T ⊕ T) := ⟪f (t n i), f (t n j)⟫_ℂ
  let D : T ⊕ T → T ⊕ T → ℂ
    | .inl i, .inl j => ⟪f i,f j⟫_ℂ
    | .inr i, .inr j => ⟪f i,f j⟫_ℂ
    | _, _ => 0
  have conv (i j) : Tendsto (fun n => A n i j) atTop (𝓝 (D i j)) := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact tendsto_const_nhds
      | inr j => exact cross i j
    | inr i =>
      cases j with
      | inl j =>
        have h := (continuous_star.tendsto (0 : ℂ)).comp (cross j i)
        simpa only [Function.comp_def,Complex.star_def,inner_conj_symm,map_zero,D,A,t,
          Sum.elim_inl,Sum.elim_inr,id_eq] using h
      | inr j => simp [A,t,D,unit]
  have separate : ∀ i ∈ l.map Sum.inl, ∀ j ∈ r.map Sum.inr, D i j = 0 := by
    intro i hi j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    rfl
  have h := wick_limit (A := A) conv (l.map Sum.inl ++ r.map Sum.inr)
  rw [wick_factor D _ _ separate,wick_map,wick_map] at h
  simp_rw [GaussianBlocks.split f,gaussian_wick]
  exact h

end
end Theory.FreeField
