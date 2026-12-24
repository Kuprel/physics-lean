import math.FieldLocality
import physics.Axioms
import physics.ExperimentalConditions
import physics.LabInterference
import physics.PhysicalConsequences

namespace Theory
noncomputable section
open Axioms ExperimentalConditions PremiseLinks LabInterference LocalPairs
open scoped NNReal

open FieldLocality
variable {Frame Site Link E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Experiment Frame Site Link) (K : Controls Site E)

namespace FieldLocality

/-- A complete binary table already covers the fringe detector. -/
theorem registered (binary : E26 T)
    (logged : ∀ p q, ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, ∀ x : E, x ≠ 0 →
      ∀ z : ℂ, z = 1 ∨ z = Complex.I → (phase V z (U x),phase V z x) ∈ T.records p q) :
    E27 T K :=
  fun p q U hu V hv x hx z hz => binary p q _ (logged p q U hu V hv x hx z hz)

/-- The changed-expectation link once required by the unitary proof. -/
theorem detected (record : FieldDetection T K) (p q : Site)
    (U) (hu : U ∈ K.gates p) (V) (hv : V ∈ K.gates q)
    (change : ¬ NoSignal U V.toLinearMap) : Connects T p q := by
  by_contra missing
  exact change (no_signal_of_phases (K.iso _ _ hu) (K.iso _ _ hv)
    fun x hx z hz => Classical.byContradiction fun ne => missing (record.2 p q U hu V hv x hx z hz ne))

theorem local_of_no_link (record : FieldDetection T K) {p q : Site} (none : ¬ Connects T p q) :
    Local T K p q := by
  have h : ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, NoSignal U V.toLinearMap :=
    fun U hu V hv => Classical.byContradiction fun bad => none (detected T K record p q U hu V hv bad)
  have comm (A B C : Module.End ℂ E) (ha : Observables K p A) (hb : Observables K q B)
      (adj : ∀ u v, inner ℂ u (B v) = inner ℂ (C u) v) : A * B = B * A := by
    apply LocalPairs.remote (K.gates p)
      ((fun V : E ≃ₗ[ℂ] E => V.toLinearMap) '' K.gates q) (K.iso p) _ ha hb adj
    rintro U hu _ ⟨V,hv,rfl⟩
    exact h U hu V hv
  refine ⟨fun r hr => Classical.byContradiction fun ne => none (record.1 _ _ _ hr ne),?_,h,comm⟩
  · exact fun U hu V hv x hx z hz => Classical.byContradiction fun ne => none (record.2 _ _ U hu V hv x hx z hz ne)

/-- The speed c bounds every recorded link in every frame. Such a speed
exists exactly when A21 and A22 hold (`forward_cone_iff`). -/
def Bounds (c : ℝ) : Prop := 0 < c ∧ ∀ i l, (T.dist i l : ℝ) ≤ c * T.dt i l

/-- At every such speed, spacelike separated sites commute. -/
theorem commutation_at {c : ℝ} (speed : Bounds T c) (record : FieldDetection T K) {p q : Site}
    (out : Outside T c p q) : Local T K p q := by
  obtain ⟨i,far⟩ := out
  apply local_of_no_link T K record
  rintro ⟨l,hit⟩
  exact far.not_ge ((show (T.gap i p q : ℝ) ≤ T.dist i l from (hit i).2).trans
    ((speed.2 i l).trans (mul_le_mul_of_nonneg_left (hit i).1 speed.1.le)))

/-- One common speed works for all controls, tests and input vectors. -/
theorem spacelike_commutation (forward : A21 T.dt) (record : FieldDetection T K)
    (speed : A22 T.dt T.dist) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (T.dist i l : ℝ) ≤ c * T.dt i l) ∧
    ∀ p q, Outside T c p q → Local T K p q := by
  obtain ⟨c,hc,bound⟩ := PhysicalConsequences.forward_cone _ _ forward speed
  exact ⟨c,hc,bound,fun _ _ out => commutation_at T K ⟨hc,bound⟩ record out⟩

section Algebras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Site → Type*} [∀ p, CStarAlgebra (A p)]
    (ρ : ∀ p, A p →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- The entire algebras commute. The same bound also controls every
complete local instrument, including ones with infinitely many outcomes. -/
theorem field_algebras (forward : A21 T.dt) (record : FieldDetection T (controls ρ))
    (speed : A22 T.dt T.dist) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (T.dist i l : ℝ) ≤ c * T.dt i l) ∧
    ∀ p q, Outside T c p q →
      (∀ a b, (ρ p a).toLinearMap * (ρ q b).toLinearMap =
        (ρ q b).toLinearMap * (ρ p a).toLinearMap) ∧
      ∀ {ι : Type*} (L : ι → A p), Complete (fun i => (ρ p (L i)).toLinearMap) →
        ∀ b x y, HasSum (fun i => inner ℂ (ρ p (L i) x) (ρ q b (ρ p (L i) y)))
          (inner ℂ x (ρ q b y)) := by
  obtain ⟨c,hc,bound,loc⟩ := spacelike_commutation T _ forward record speed
  refine ⟨c,hc,bound,fun p q far => ?_⟩
  have comm (a : A p) (b : A q) := (loc p q far).commute _ _
    (ContinuousLinearMap.adjoint (ρ q b)).toLinearMap (generates_algebra ρ p a)
    (generates_algebra ρ q b) (fun u v => (ContinuousLinearMap.adjoint_inner_left (ρ q b) v u).symm)
  exact ⟨comm,fun L h b => unchanged _ h _ (fun i => comm (L i) b)⟩
end Algebras

/-- Why A21 needs the experimental clause. With no registered links the
two timing constraints alone allow even a deterministic changed bit. -/
theorem timing_alone (ops : Controls Bool E) :
    ∃ S : Experiment Unit Bool Empty, A21 S.dt ∧ A22 S.dt S.dist ∧
      Outside S 1 false true ∧ ¬ FieldDetection S ops := by
  let S : Experiment Unit Bool Empty :=
    ⟨fun _ l => l.elim, fun _ l => l.elim, fun _ _ _ => 0, fun _ _ _ => 1,
      fun _ _ => {(0,1)}⟩
  refine ⟨S,fun _ l => l.elim,⟨1,one_pos,fun _ l => l.elim⟩,⟨(),by simp [S]⟩,?_⟩
  intro h
  obtain ⟨l,_⟩ := h.1 false true (0,1) (Set.mem_singleton _) zero_ne_one
  exact l.elim
end FieldLocality
end
end Theory
