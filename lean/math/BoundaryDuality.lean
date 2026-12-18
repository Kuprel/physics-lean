import math.FiniteResponses
import math.VacuumDictionary

/-!
# Two time steps for testing an exact dictionary

Interleave arbitrary observables with four time letters ±a, ±b. If a/b is
irrational, these generate a dense subgroup. The group laws let us expand
each subgroup time into a common word. In finite dimensions, testing words
shorter than the sum of the dimensions then suffices. With finitely many
observables this gives a finite family of scalar equalities. The underlying
theories and the convergence of their source prescriptions are still inputs.
-/
namespace Theory.CyclicDictionary
noncomputable section
open Module Filter

variable {H K Obs Src R : Type*} {a b : ℝ}

structure Flow (U : ℝ → H → H) : Prop where
  zero : ∀ x, U 0 x = x
  add : ∀ t s x, U (t+s) x = U t (U s x)

def tick (a b : ℝ) (i : Bool × Bool) : ℝ :=
  let t := if i.1 then a else b
  if i.2 then t else -t

def samples (a b : ℝ) : (Bool × Bool ⊕ Obs) → (ℝ ⊕ Obs) := Sum.map (tick a b) id

private def flip (i : Bool × Bool) := (i.1,!i.2)

theorem samples_star (a b : ℝ) (j : Obs → Obs) (d : Bool × Bool ⊕ Obs) :
    samples a b (Sum.map flip j d) = Sum.map Neg.neg j (samples a b d) := by
  rcases d with ⟨u,v⟩|d
  · cases v <;> simp [samples,flip,tick]
  · rfl

private def expressible (a b t : ℝ) :=
  ∃ v : List (Bool × Bool), (v.map (tick a b)).sum = t

private theorem combine {t s : ℝ} (h : expressible a b t) (g : expressible a b s) :
    expressible a b (t+s) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  exact ⟨v ++ w, by rw [List.map_append,List.sum_append]⟩

private theorem express {t : ℝ} (h : t ∈ AddSubgroup.closure ({a,b} : Set ℝ)) :
    expressible a b t ∧ expressible a b (-t) := by
  induction h using AddSubgroup.closure_induction with
  | mem t ht =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨⟨[(true,true)],by simp [tick]⟩,⟨[(true,false)],by simp [tick]⟩⟩
    · exact ⟨⟨[(false,true)],by simp [tick]⟩,⟨[(false,false)],by simp [tick]⟩⟩
  | zero => exact ⟨⟨[],rfl⟩,⟨[],by simp⟩⟩
  | add t s _ _ ht hs =>
    rw [neg_add]
    exact ⟨combine ht.1 hs.1,combine ht.2 hs.2⟩
  | neg t _ ht => rw [neg_neg];exact ⟨ht.2,ht.1⟩

abbrev times (a b : ℝ) := AddSubgroup.closure ({a,b} : Set ℝ)

def included (a b : ℝ) : (times a b ⊕ Obs) → (ℝ ⊕ Obs) :=
  Sum.map (fun t => t.val) id

theorem dense_included [TopologicalSpace Obs] (irr : Irrational (a/b)) :
    DenseRange (included (Obs := Obs) a b) := by
  rintro (t|i)
  · have d : DenseRange (fun t : times a b => t.val) := by
      rw [DenseRange,Subtype.range_coe_subtype]
      exact dense_addSubgroupClosure_pair_iff.mpr irr
    exact d.induction_on t (isClosed_closure.preimage continuous_inl)
      (fun q => subset_closure ⟨Sum.inl q,rfl⟩)
  · exact subset_closure ⟨Sum.inr i,rfl⟩

variable {Ω : H} {ω : K} {U : ℝ → H → H} {V : ℝ → K → K}
  {A : Obs → H → H} {B : Obs → K → K} {adj : Obs → Obs}

theorem run_ticks (u : Flow U) (v : List (Bool × Bool)) (w : List (Bool × Bool ⊕ Obs)) :
    word (act U A ∘ samples a b) Ω (v.map Sum.inl ++ w) =
      U (v.map (tick a b)).sum (word (act U A ∘ samples a b) Ω w) := by
  induction v with
  | nil => simp [u.zero]
  | cons i v ih =>
    rw [List.map_cons,List.cons_append,word,ih,List.map_cons,List.sum_cons,u.add]
    rfl

/-- A common expansion on both sides, even if their state spaces differ. -/
theorem expand (u : Flow U) (v : Flow V) (w : List (times a b ⊕ Obs)) :
    ∃ q : List (Bool × Bool ⊕ Obs),
      word (act U A ∘ samples a b) Ω q = word (act U A) Ω (w.map (included a b)) ∧
      word (act V B ∘ samples a b) ω q = word (act V B) ω (w.map (included a b)) := by
  induction w with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i w ih =>
    obtain ⟨q,h,k⟩ := ih
    cases i with
    | inr i =>
      exact ⟨.inr i :: q,by rw [word,h];rfl,by rw [word,k];rfl⟩
    | inl t =>
      obtain ⟨s,e⟩ := (express t.property).1
      exact ⟨s.map Sum.inl ++ q,by rw [run_ticks u,e,h];rfl,by rw [run_ticks v,e,k];rfl⟩

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]

theorem sampled_dictionary (h : Regular Ω U A adj) (k : Regular ω V B adj)
    (u : Flow U) (v : Flow V) (irr : Irrational (a/b))
    (f : ∀ q, response (act U A ∘ samples a b) Ω q = response (act V B ∘ samples a b) ω q) :
    ∃! T : H ≃ₗᵢ[ℂ] K, Dictionary (act U A) (act V B) Ω ω T := by
  let : TopologicalSpace Obs := ⊥
  let : DiscreteTopology Obs := ⟨rfl⟩
  refine dense_dictionary h.total k.total h.paired k.paired (dense_included irr)
    (k := Sum.map Neg.neg adj) ?_ h.action_continuous k.action_continuous ?_
  · rintro (t|i) <;> rfl
  · intro w
    obtain ⟨q,hq,kq⟩ := expand (Ω := Ω) (ω := ω) (A := A) (B := B) u v w
    have e := f q
    rw [response,response,hq,kq] at e
    exact e

variable {l : Filter R} [l.NeBot] {p : Src → R → List (ℂ × List (ℝ ⊕ Obs))}
    {Z W : Src → ℂ}

theorem finite_duality_iff [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    (h : Regular Ω U A adj) (k : Regular ω V B adj)
    (z : Generates l p Ω U A Z) (w : Generates l p ω V B W)
    (u : Flow U) (v : Flow V) (irr : Irrational (a/b)) :
    Duality Ω ω U V A B Z W ↔
      ∀ q : List (Bool × Bool ⊕ Obs), q.length < finrank ℂ H + finrank ℂ K →
        response (act U A) Ω (q.map (samples a b)) =
        response (act V B) ω (q.map (samples a b)) := by
  constructor
  · intro e q _
    obtain ⟨_,hT⟩ := e.dictionary
    exact hT.responses _
  · intro f
    have g := finite_responses (Ω := Ω) (ω := ω)
      (h.paired.map (samples_star a b adj)) (k.paired.map (samples_star a b adj))
      (fun q bound => by rw [response,response,word_map,word_map];exact f q bound)
    obtain ⟨T,hT,_⟩ := sampled_dictionary h k u v irr g
    exact ⟨T,hT.1,fun t => hT.2 (.inl t),fun i => hT.2 (.inr i),
      source_eq z w hT.responses⟩

end
end Theory.CyclicDictionary
