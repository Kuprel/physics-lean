import FromAxioms.BitProtocols

/-!
# Preparing the signal bit from operational data

The elementary detector is represented by its original test
probabilities. Any two distinct raw preparations suffice. The pair
experiment with the reference bit certifies their distinguishability.
The separating coordinate need not itself be an available exact test
in the chosen set of readouts. A12 gives a usable contrast.
-/
namespace FromAxioms.SignalBit
open SourceNode ModelOperations BitProtocols Charges ChargeTests
noncomputable section

variable {S B J T U : Type*} [Nonempty B] (E : StateFromTests.Experiment S B J T U)
  {n : ℕ} (tests : Fin n → U)
  (a4 : A4 E) (a5 : A5 E) (a7 : A7 E tests) (a8 : A8 E tests) (a9 : A9 E)
  (O : Operations (T → ℝ)) (chart : O.states = Set.range E.read)

include a4 a5 a7 a8 a9 chart in
theorem distinguish {s t : S} (hne : s ≠ t) :
    ∃ d : Bit O, ((d.low : T → ℝ) = E.read s ∧ (d.high : T → ℝ) = E.read t) ∨
      ((d.low : T → ℝ) = E.read t ∧ (d.high : T → ℝ) = E.read s) := by
  have h : E.read s ≠ E.read t := fun eq =>
    hne (state_separation E tests a4 a5 a7 a8 a9 eq)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let e : Module.Dual ℝ (T → ℝ) := LinearMap.proj i
  have valid : Set.MapsTo e O.states (Set.Icc 0 1) := by
    rw [chart]
    rintro _ ⟨x,rfl⟩
    exact E.probLeft x i
  let state (x : S) : O.states := ⟨E.read x,chart.symm ▸ Set.mem_range_self x⟩
  rcases lt_or_gt_of_ne hi with lt|gt
  · exact ⟨⟨state s,state t,e,valid,lt⟩,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨state t,state s,e,valid,gt⟩,.inr ⟨rfl,rfl⟩⟩

include a4 a5 a7 a8 a9 chart in
theorem detector {s t : S} (hne : s ≠ t) (a1 : A1 O) (a12 : A12 O) :
    ∃ (d : Bit O) (f : Module.Dual ℝ (T → ℝ)), f ∈ O.effects ∧ f d.low < f d.high ∧
      (∀ z, f (record d a1 z) = output d f z) ∧
      ∀ {Frame Protocol Event : Type} (prob : Frame → Protocol → Event → ℝ),
        A19 prob → ∀ m : ℕ, 0 < m → ∀ q r,
        probe d a1 prob (copies m (family q r)) 0 →
        probe d a1 prob (copies m (family q r)) 1 →
        Consistent (family q r) ∧ q = 2/3 ∧ r = -1 := by
  obtain ⟨d,_⟩ := distinguish E tests a4 a5 a7 a8 a9 O chart hne
  obtain ⟨f,hf,hlt⟩ := contrast d a12
  exact ⟨d,f,hf,hlt,response d a1 f,fun p hp _ hm _ _ =>
    gauge_anomaly_cancellation d a1 a12 p hp hm⟩

section Omitted
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : Operations V) (R : Operations W) (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)

/-- A second route when one outcome can be omitted. No preparation
giving probability one, or exact availability of the test, is needed. -/
theorem omitted (a15 : A15 L R p j) (smaller : L.states.Nonempty)
    (valid : Set.MapsTo p R.states (Set.Icc 0 1)) (fires : ∃ x ∈ R.states, 0 < p x) :
    Nonempty (Bit R) := by
  obtain ⟨u,hu⟩ := smaller
  obtain ⟨x,hx,hp⟩ := fires
  have zero : j u ∈ {x ∈ R.states | p x = 0} := a15.2.subset ⟨u,hu,rfl⟩
  exact ⟨⟨⟨j u,zero.1⟩,⟨x,hx⟩,p,valid,zero.2.trans_lt hp⟩⟩

end Omitted
end
end FromAxioms.SignalBit
