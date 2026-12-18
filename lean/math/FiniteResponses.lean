import math.CyclicDictionary

/-!
# A dimension bound on the length of response tests

Run both models simultaneously on their direct sum. As soon as the span
of paired states stops growing, it is invariant under every letter. If
it grows strictly at every step, dimension bounds the number of steps.
This argument does not require cyclicity of either model.
-/
namespace Theory.CyclicDictionary
noncomputable section
open Module Submodule
open scoped InnerProductSpace

variable {E I : Type*} [AddCommGroup E] [Module ℂ E] (F : I → E →ₗ[ℂ] E) (x : E)

def reached (n : ℕ) : Submodule ℂ E :=
  span ℂ {y | ∃ v : List I, v.length < n ∧ word (fun i => F i) x v = y}

theorem reached_mono : Monotone (reached F x) := by
  intro k l e
  apply span_mono
  rintro _ ⟨v,h,rfl⟩
  exact ⟨v,h.trans_le e,rfl⟩

theorem reached_step {n : ℕ} {y : E} (h : y ∈ reached F x n) (i : I) :
    F i y ∈ reached F x (n+1) := by
  induction h using span_induction with
  | mem _ hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    exact subset_span ⟨i::v,Nat.succ_lt_succ hv,rfl⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add];exact add_mem a b
  | smul a _ _ u => rw [map_smul];exact smul_mem _ a u

theorem reached_stable {n : ℕ} (h : reached F x (n+1) ≤ reached F x n)
    (v : List I) : word (fun i => F i) x v ∈ reached F x n := by
  induction v with
  | nil => exact h (subset_span ⟨[],Nat.succ_pos n,rfl⟩)
  | cons i v ih => exact h (reached_step F x ih i)

theorem reached_all [FiniteDimensional ℂ E] (v : List I) :
    word (fun i => F i) x v ∈ reached F x (finrank ℂ E) := by
  by_contra h
  have growth (k : ℕ) (hk : k < finrank ℂ E) : reached F x k < reached F x (k+1) := by
    refine lt_of_le_not_ge (reached_mono F x (Nat.le_succ _)) ?_
    exact fun he => h (reached_mono F x hk.le (reached_stable F x he v))
  have bound (k : ℕ) (hk : k ≤ finrank ℂ E) : k ≤ finrank ℂ (reached F x k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact lt_of_le_of_lt (ih (by omega)) (finrank_lt_finrank_of_lt (growth k hk))
  have eq := Submodule.eq_top_of_finrank_eq
    (le_antisymm (reached F x (finrank ℂ E)).finrank_le (bound _ le_rfl))
  rw [eq] at h
  exact h (mem_top : _ ∈ (⊤ : Submodule ℂ E))

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {Ω : H} {ω : K} {A : I → H → H} {B : I → K → K} {j : I → I}

/-- The adjoint identity already forces complex linearity. -/
def Paired.linear (h : Paired A j) (i : I) : H →ₗ[ℂ] H where
  toFun := A i
  map_add' x y := by
    apply ext_inner_left ℂ
    intro z
    rw [h.right,inner_add_right,inner_add_right,h.right,h.right]
  map_smul' c x := by
    apply ext_inner_left ℂ
    intro z
    rw [h.right,inner_smul_right,inner_smul_right,h.right]
    rfl

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

/-- It is enough to test words of length strictly below the dimension sum. -/
theorem finite_responses (h : Paired A j) (k : Paired B j)
    (f : ∀ v : List I, v.length < finrank ℂ H + finrank ℂ K →
      response A Ω v = response B ω v) :
    ∀ v, response A Ω v = response B ω v := by
  let L (i : I) : (H × K) →ₗ[ℂ] H × K := (h.linear i).prodMap (k.linear i)
  have paired (v : List I) :
      word (fun i => L i) (Ω,ω) v = (word A Ω v,word B ω v) := by
    induction v with
    | nil => rfl
    | cons i v ih => rw [word,ih];rfl
  have agree {x : H × K} (e : x ∈ reached L (Ω,ω) (finrank ℂ (H × K))) :
      ⟪Ω,x.1⟫_ℂ = ⟪ω,x.2⟫_ℂ := by
    induction e using span_induction with
    | mem _ e =>
      obtain ⟨v,hv,rfl⟩ := e
      rw [Module.finrank_prod] at hv
      rw [paired]
      exact f v hv
    | zero => simp
    | add _ _ _ _ a b => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,a,b]
    | smul a _ _ u => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,u]
  intro v
  have z := agree (reached_all L (Ω,ω) v)
  rw [paired] at z
  exact z

end
end Theory.CyclicDictionary
