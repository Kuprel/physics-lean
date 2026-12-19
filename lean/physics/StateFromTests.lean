import math.BitGeometry
import math.ReferenceStates
import physics.Axioms

namespace Theory.StateFromTests
open Set Theory.Axioms
noncomputable section

variable {S B J T U : Type*} (E : Experiment S B J T U)

variable {n : ℕ} (tests : Fin n → U)

theorem pure_reference [Nonempty B] (h8 : A6 E tests) :
    ∃ b, coords E tests b ∈ (range (coords E tests)).extremePoints ℝ :=
  extreme_reading _ ((BitGeometry.compact_iff E tests).mpr h8)

/-- Only conditional states at an extreme full reading are used. -/
theorem factor_at_extreme (cond : ConditionalStates E) (z : J)
    (pureBit : E.bit (E.right z) ∈ (range E.bit).extremePoints ℝ)
    (e : T) (f : U) :
    E.both z e f = E.read (E.left z) e * E.bit (E.right z) f := by
  apply factor_of_split E z e pureBit _ f
  intro p hp hq
  obtain ⟨u,hu⟩ := (cond z e).1 hp
  obtain ⟨v,hv⟩ := (cond z e).2 hq
  exact ⟨u,v,hu,hv⟩

/-- Purity precludes correlations with the tested system. -/
theorem factor (h5 : ConditionalStates E) (h7 : BitCoordinates E tests) (z : J)
    (pureBit : coords E tests (E.right z) ∈ (range (coords E tests)).extremePoints ℝ)
    (e : T) (f : U) :
    E.both z e f = E.read (E.left z) e * E.bit (E.right z) f :=
  factor_at_extreme E h5 z (extreme_of_coords E pureBit
    (fun _ h => congrArg E.bit (h7.1 h))) e f

/-- A9 is only needed with one reference. Its readings may have
arbitrary cardinality and distinct labels may have the same readings. -/
theorem separation_at_extreme (b : B)
    (pureBit : E.bit b ∈ (range E.bit).extremePoints ℝ)
    (pair : ∀ x, ∃ z, E.left z = x ∧ E.right z = b)
    (cond : ConditionalStates E) (joint : A11 E) : Function.Injective E.read := by
  have cover (x) : ∃ z, E.left z = x ∧ E.bit (E.right z) = E.bit b := by
    obtain ⟨z,hx,hb⟩ := pair x
    exact ⟨z,hx,congrArg E.bit hb⟩
  apply (injective_iff_on_reference E (E.bit b) cover
    (fun z hz => factor_at_extreme E cond z (by rwa [hz]))).mpr
  intro z w hz hw left both
  exact congrArg E.left (joint z w left (hz.trans hw.symm) both)

/-- Compactness of the full readings replaces the finite coordinate
hypotheses A4 and A6. A single preparation suffices in place of A5. -/
theorem separation_of_compact [Nonempty B] (compact : IsCompact (range E.bit))
    (pair : A9 E) (cond : ConditionalStates E) (joint : A11 E) :
    Function.Injective E.read := by
  obtain ⟨b,hb⟩ := extreme_reading E.bit compact
  exact separation_at_extreme E b hb (fun x => pair x b) cond joint

/-- A common deterministic reference reading suffices. Its realization
may depend on the preparation being tested. -/
theorem separation_of_deterministic (r : U → ℝ) (det : ∀ f, r f = 0 ∨ r f = 1)
    (pair : ∀ x, ∃ z, E.left z = x ∧ E.bit (E.right z) = r) (joint : A11 E) :
    Function.Injective E.read :=
  (deterministic_reference E r det pair).mpr fun z w hz hw left both =>
    congrArg E.left (joint z w left (hz.trans hw.symm) both)

/-- With even one mixed reference reading, full pairing and local
tomography alone no longer guarantee separation. Two preparations
with the same left readings can use the two ends of the cell interval. -/
theorem mixed_counterexample {r : U → ℝ} (prob : ∀ f, r f ∈ Icc (0:ℝ) 1)
    {f : U} (mixed : 0 < r f ∧ r f < 1) :
    ∃ F : Experiment Bool Unit Bool Unit U, F.bit () = r ∧ A9 F ∧ A11 F ∧
      ¬ Function.Injective F.read := by
  refine ⟨endpointTables r prob,rfl,fun x _ => ⟨x,rfl,rfl⟩,
    fun _ _ _ _ both => endpoints_injective prob mixed both,?_⟩
  intro inj
  exact Bool.false_ne_true (inj (a₁ := false) (a₂ := true) rfl)

/-- In the other direction, a deterministic left preparation and A9,
A11 derive separation by the full bit readings. A list which determines
those readings therefore gives A4. -/
theorem coordinates_of_deterministic (x : S)
    (det : ∀ e, E.read x e = 0 ∨ E.read x e = 1)
    (pair : A9 E) (joint : A11 E)
    (complete : ∀ b c, coords E tests b = coords E tests c → E.bit b = E.bit c) :
    A4 E tests := by
  intro b c same
  obtain ⟨z,hx,hb⟩ := pair x b
  obtain ⟨w,hy,hc⟩ := pair x c
  have left : E.read (E.left z) = E.read (E.left w) := by rw [hx,hy]
  have right : E.bit (E.right z) = E.bit (E.right w) := by rw [hb,hc,complete b c same]
  have both : E.both z = E.both w := by
    funext e f
    rw [deterministic_cell E z e f (.inl (by rw [hx]; exact det e)),
      deterministic_cell E w e f (.inl (by rw [hy]; exact det e)), left, right]
  exact hb.symm.trans ((congrArg E.right (joint z w left right both)).trans hc)

/-- No injectivity of E.read is assumed. -/
theorem separation (h4 : A9 E) (h5 : ConditionalStates E) (h7 : BitCoordinates E tests)
    (h8 : A6 E tests) (h9 : A11 E) : Function.Injective E.read := by
  let _ := h7.2
  obtain ⟨b,hb⟩ := pure_reference E tests h8
  exact separation_at_extreme E b (extreme_of_coords E hb
    (fun _ h => congrArg E.bit (h7.1 h))) (fun x => h4 x b) h5 h9

/-- State representation as a canonical equivalence with the attainable probability assignments. -/
def representation (h4 : A9 E) (h5 : ConditionalStates E) (h7 : BitCoordinates E tests)
    (h8 : A6 E tests) (h9 : A11 E) : S ≃ range E.read :=
  Equiv.ofInjective E.read (separation E tests h4 h5 h7 h8 h9)

/-- The equivalence preserves the original success probability of every test. -/
theorem representation_apply (h4 : A9 E) (h5 : ConditionalStates E) (h7 : BitCoordinates E tests)
    (h8 : A6 E tests) (h9 : A11 E) (x : S) (e : T) :
    (representation E tests h4 h5 h7 h8 h9 x).val e = E.read x e := rfl
end
end Theory.StateFromTests
