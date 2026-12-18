import math.DenseDictionary

/-!
# Matching time evolution, observables and sources

Take a fixed set of observable labels with adjoints. Add real time evolution
as another class of labels. Equality of scalar vacuum responses at rational
times suffices for the whole dictionary if the evolutions are strongly
continuous, negative times give adjoints and the vacuum is cyclic on both
sides. The observables need not commute.

A regulated source prescription specifies common coefficients and ordered
words. Each model must converge to its own source functional. Uniqueness
of limits then supplies the last equality in the dictionary.
-/

namespace Theory.CyclicDictionary
noncomputable section
open CyclicIsometry Filter
open scoped InnerProductSpace Topology

variable {H K Obs Src R : Type*}

/-- Exact matching predicate on two independently specified models. -/
def Duality [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (Ω : H) (ω : K) (U : ℝ → H → H) (V : ℝ → K → K) (A : Obs → H → H)
    (B : Obs → K → K) (Z W : Src → ℂ) : Prop :=
  ∃ T : H ≃ₗᵢ[ℂ] K, T Ω = ω ∧ (∀ t x, T (U t x) = V t (T x)) ∧
    (∀ i x, T (A i x) = B i (T x)) ∧ ∀ s, Z s = W s

def act (U : ℝ → H → H) (A : Obs → H → H) : (ℝ ⊕ Obs) → H → H := Sum.elim U A

def rational : (ℚ ⊕ Obs) → (ℝ ⊕ Obs) := Sum.map Rat.cast id

theorem dense_times [TopologicalSpace Obs] : DenseRange (rational (Obs := Obs)) := by
  rintro (t|i)
  · refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on t
      (isClosed_closure.preimage continuous_inl) ?_
    exact fun q => subset_closure ⟨Sum.inl q,rfl⟩
  · exact subset_closure ⟨Sum.inr i,rfl⟩

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {Ω : H} {ω : K} {U : ℝ → H → H} {V : ℝ → K → K}
  {A : Obs → H → H} {B : Obs → K → K} {Z W : Src → ℂ}

/-- Quantities to verify within each of the two models separately. -/
structure Regular (Ω : H) (U : ℝ → H → H) (A : Obs → H → H)
    (adj : Obs → Obs) : Prop where
  total : Total (word (act U A) Ω)
  time : Paired U Neg.neg
  observable : Paired A adj
  continuous : ∀ x, Continuous (fun t => U t x)

variable {adj : Obs → Obs}

theorem Regular.paired (h : Regular Ω U A adj) :
    Paired (act U A) (Sum.map Neg.neg adj) := by
  rintro (t|i)
  · exact h.time t
  · exact h.observable i

theorem Regular.action_continuous [TopologicalSpace Obs] [DiscreteTopology Obs]
    (h : Regular Ω U A adj) (x : H) :
    Continuous (fun i => act U A i x) :=
  continuous_sum_dom.mpr ⟨h.continuous x,continuous_of_discreteTopology⟩

/-- A finite linear combination of word evaluations at each regulator. -/
def evaluate (f : List (ℝ ⊕ Obs) → ℂ) (p : List (ℂ × List (ℝ ⊕ Obs))) : ℂ :=
  (p.map (fun x => x.1 * f x.2)).sum

def Generates (l : Filter R) (p : Src → R → List (ℂ × List (ℝ ⊕ Obs)))
    (Ω : H) (U : ℝ → H → H) (A : Obs → H → H) (Z : Src → ℂ) : Prop :=
  ∀ s, Tendsto (fun r => evaluate (response (act U A) Ω) (p s r)) l (𝓝 (Z s))

variable {l : Filter R} [l.NeBot] {p : Src → R → List (ℂ × List (ℝ ⊕ Obs))}

theorem source_eq (z : Generates l p Ω U A Z) (w : Generates l p ω V B W)
    (h : ∀ v, response (act U A) Ω v = response (act V B) ω v) : ∀ s, Z s = W s := by
  have e := funext h
  intro s
  have hz := z s
  rw [e] at hz
  exact tendsto_nhds_unique hz (w s)

/-- Scalar data with no unitary or source equality among the tests. -/
def Matches (Ω : H) (ω : K) (U : ℝ → H → H) (V : ℝ → K → K)
    (A : Obs → H → H) (B : Obs → K → K) : Prop :=
  ∀ v : List (ℚ ⊕ Obs),
    response (act U A) Ω (v.map rational) = response (act V B) ω (v.map rational)

theorem Duality.dictionary (h : Duality Ω ω U V A B Z W) :
    ∃ T : H ≃ₗᵢ[ℂ] K, Dictionary (act U A) (act V B) Ω ω T := by
  obtain ⟨T,e,u,a,_⟩ := h
  refine ⟨T,e,?_⟩
  rintro (t|i)
  · exact u t
  · exact a i

variable [CompleteSpace H] [CompleteSpace K]

theorem rational_dictionary (h : Regular Ω U A adj) (k : Regular ω V B adj)
    (m : Matches Ω ω U V A B) :
    ∃! T : H ≃ₗᵢ[ℂ] K, Dictionary (act U A) (act V B) Ω ω T := by
  let : TopologicalSpace Obs := ⊥
  let : DiscreteTopology Obs := ⟨rfl⟩
  apply dense_dictionary h.total k.total h.paired k.paired dense_times
    (k := Sum.map Neg.neg adj) _ h.action_continuous k.action_continuous m
  rintro (t|i)
  · simp [rational]
  · rfl

theorem duality_iff (h : Regular Ω U A adj) (k : Regular ω V B adj)
    (z : Generates l p Ω U A Z) (w : Generates l p ω V B W) :
    Duality Ω ω U V A B Z W ↔ Matches Ω ω U V A B := by
  constructor
  · intro e
    obtain ⟨T,hT⟩ := e.dictionary
    exact fun v => hT.responses (v.map rational)
  · intro m
    obtain ⟨T,hT,_⟩ := rational_dictionary h k m
    exact ⟨T,hT.1,fun t => hT.2 (.inl t),fun i => hT.2 (.inr i),
      source_eq z w hT.responses⟩

end
end Theory.CyclicDictionary
