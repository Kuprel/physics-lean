import math.CyclicDictionary

/-!
# Restricting a dictionary to a dense set of probes

Vacuum responses on a dense, adjoint-closed alphabet suffice. The cyclic
hypothesis is on the original alphabet. Its restriction follows by moving
one letter at a time to the other side of the inner product.
-/
namespace Theory.CyclicDictionary
noncomputable section
open CyclicIsometry
open scoped InnerProductSpace

variable {H K I D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {Ω : H} {ω : K} {A : I → H → H} {B : I → K → K}
  {j : I → I} {a : D → I}

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem word_map (a : D → I) (v : List D) :
    word (A ∘ a) Ω v = word A Ω (v.map a) := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [List.map_cons,word,word,ih];rfl

theorem Paired.map (h : Paired A j) {k : D → D} (e : ∀ d, a (k d) = j (a d)) :
    Paired (A ∘ a) k := by
  intro i x y
  simp only [Function.comp_apply,e,h (a i)]

variable [TopologicalSpace I]

/-- Weak continuity in the labels is sufficient for cyclicity. -/
theorem dense_total (h : Paired A j) (ta : Total (word A Ω)) (d : DenseRange a)
    (c : ∀ x y, Continuous (fun i => ⟪A i x,y⟫_ℂ)) :
    Total (word (A ∘ a) Ω) := by
  intro x hx
  apply ta
  intro v
  induction v generalizing x with
  | nil => exact hx []
  | cons i v ih =>
    rw [word,h]
    apply ih
    intro w
    rw [← h]
    exact d.induction_on i (isClosed_eq (c _ _) continuous_const) (fun b => hx (b :: w))

variable [CompleteSpace H] [CompleteSpace K]

theorem dense_dictionary (ta : Total (word A Ω)) (tb : Total (word B ω))
    (ha : Paired A j) (hb : Paired B j) (d : DenseRange a)
    {k : D → D} (e : ∀ t, a (k t) = j (a t))
    (ca : ∀ x, Continuous (fun i => A i x)) (cb : ∀ x, Continuous (fun i => B i x))
    (h : ∀ v : List D, response A Ω (v.map a) = response B ω (v.map a)) :
    ∃! U : H ≃ₗᵢ[ℂ] K, Dictionary A B Ω ω U := by
  have u := dense_total ha ta d (fun x _ => (ca x).inner continuous_const)
  have v := dense_total hb tb d (fun x _ => (cb x).inner continuous_const)
  have f : ∀ w, response (A ∘ a) Ω w = response (B ∘ a) ω w := by
    intro w
    rw [response,response,word_map,word_map]
    exact h w
  obtain ⟨U,hU,_⟩ := of_responses u v (ha.map e) (hb.map e) f
  have lift (i : I) (x : H) : U (A i x) = B i (U x) :=
    d.induction_on i (isClosed_eq (U.continuous.comp (ca x)) (cb (U x)))
      (fun t => hU.2 t x)
  exact ⟨U,⟨hU.1,lift⟩,fun _ h' => unique ta h' ⟨hU.1,lift⟩⟩

end
end Theory.CyclicDictionary
