import FromAxioms.BitBall

/-!
# Counting the measured ball and reading qubit probabilities

Fix the dimension using the pair experiment. The counting argument
does not choose a new chart for the original preparations or tests.
-/
namespace FromAxioms
noncomputable section
open Set Metric StateCount QuantumTheory Laboratory Reconstruction SourceNode
open ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise RealInnerProductSpace ComplexOrder

namespace BitBall
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The density operator in the coordinates of the measured ball. -/
def density (x : E) := Qubit.ρ (x 0) (x 1) (x 2)

theorem radius (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, sq]

theorem positive (x : E) : (density x).PosSemidef ↔ x ∈ closedBall 0 1 := by
  rw [density, Qubit.ρ_posSemidef_iff, ← radius, mem_closedBall, dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

theorem densities : BijOn density (closedBall 0 1)
    {X : Matrix (Fin 2) (Fin 2) ℂ | X.PosSemidef ∧ X.trace = 1} := by
  refine ⟨fun x hx => ⟨(positive x).mpr hx,Qubit.ρ_trace ..⟩,?_,?_⟩
  · intro x _ y _ eq
    obtain ⟨h₀,h₁,h₂⟩ := Qubit.ρ_injective eq
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro X ⟨psd,tr⟩
    obtain ⟨⟨a,b,c⟩,h,-⟩ := Qubit.hermitian_trace_one X psd.isHermitian tr
    let x : E := !₂[a,b,c]
    have eq : density x = X := h.symm
    exact ⟨x,(positive x).mp (eq.symm ▸ psd),eq⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : ModelOperations.Operations V}
  {K : V →ᵃ[ℝ] E}

/-- In one chart the states exhaust the density matrices, pure states
are projectors, and each separating test reads the trace against its pole. -/
structure QubitReadings (O : ModelOperations.Operations V) (K : V →ᵃ[ℝ] E) : Prop where
  states : BijOn (density ∘ K) O.states {X | X.PosSemidef ∧ X.trace = 1}
  pure : ∀ x ∈ O.states, x ∈ O.states.extremePoints ℝ ↔ density (K x) * density (K x) = density (K x)
  trace : ∀ e ∈ O.effects, ∀ x ∈ O.states, ∀ y ∈ O.states, e x = 1 → e y = 0 →
    ∀ z ∈ O.states, (density (K x) * density (K z)).trace = (e z : ℂ)

theorem Represents.qubit (h : Represents O K) : QubitReadings O K := by
  refine ⟨densities.comp h.states,?_,?_⟩
  · intro x hx
    rw [← h.states.injOn.mem_image_iff (show O.states.extremePoints ℝ ⊆ O.states from extremePoints_subset) hx, h.pure,
      mem_sphere, dist_zero_right, density, Qubit.ρ_pure_iff, ← radius]
    constructor <;> intro r <;> nlinarith [norm_nonneg (K x)]
  · intro e he x hx y hy yes no z hz
    rw [density, density, Qubit.born_rule, h.probability e he x hx y hy yes no z hz]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

end BitBall

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  (a1 : A1.weighted O d) (a4 : A4.marginals O d)
  (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
  {n : ℕ} (p : Fin n → (O 2).effects) (distinct : A7.distinct O)
  (a7 : A7 (comparison O d a1 a4 a5 a6 a9) p)
  (a8 : A8 (comparison O d a1 a4 a5 a6 a9) p)
local notation "refBit" => reference O d a1 a4 a5 a6 a9 p distinct a7 a8
local notation "L₀" => labs O d a1 a4 a5 a6 a9
variable
    (a2 : A2.inverse (O 4)) (a3 : ∀ n, 1 ≤ n → A3 (O n))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A6 (O (k*2)) (JointOutcomes.table (labs O d a1 a4 a5 a6 a9) hk (by decide) e f))
    (a10 : A10.centered O (reference O d a1 a4 a5 a6 a9 p distinct a7 a8))
    (bitMotion : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      observed m.D = O → A10.actual m ρ → A11 ρ m.reduction.states (fun _ => ()))
    (a12 : A12 (O 2)) (a13 : A13.sites (tables (labs O d a1 a4 a5 a6 a9)) O)
    (omissions : TestExtension.Subspaces O) (nested : A18.nested O)

include a2 a3 cells a10 bitMotion a12 a13 omissions nested

/-- Build the apparatus before choosing the pair paths and register controls. -/
theorem measured_apparatus :
    ∃ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O ∧ ∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b := by
  obtain ⟨c,ρ,closed⟩ := a10
  let m : Measurements F := ⟨refBit,c⟩
  have original : observed m.D = O := same O d a1 a4 a5 a6 a9
  have records : JointOutcomes.Available m.D := by
    intro k hk
    refine ⟨units O d a1 a4 a5 a6 a9 hk (by decide),?_⟩
    intro e he f hf
    change A6 (observed m.D (k*2)) (JointOutcomes.table L₀ hk (by decide) e f)
    rw [original]
    exact cells k hk e he f hf
  let s := FiniteControls.apparatus m (by rw [original]; exact a12) records ρ (fun _ => ())
    (by rw [original]; exact a2) (by rw [original]; exact a3)
    closed (bitMotion m ρ original closed) (by rw [original]; exact a13)
    (by rw [original]; exact omissions) (by rw [original]; exact nested)
  exact ⟨s,original,fun _ _ _ _ => rfl⟩

local notation "apparatusExists" => measured_apparatus O d a1 a4 a5 a6 a9 p distinct a7 a8
  a2 a3 cells a10 bitMotion a12 a13 omissions nested

/-- The dimension of the observed ball comes from the shared two-bit
experiment. The argument uses no register controls or pair motion. -/
theorem three_dimensional_bit_ball :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), BitBall.Represents (O 2) K := by
  obtain ⟨k,K,count,ball⟩ := bit_state_ball O d a1 a4 a5 a6 a9 p distinct a7 a8
    a10 bitMotion a12 omissions
  obtain ⟨s,-,-⟩ := apparatusExists
  let inv := ObservableReconstruction.invariant s.ρ s.stable
  let _ := ObservableControls.compact s.ρ inv s.m.reduction.shape s.a10
  let _ := ObservableControls.topological_group s.ρ inv s.m.reduction.shape
  obtain ⟨_,_,hk⟩ := model_meets_pair_hypotheses s.model
  have dim : Module.finrank ℝ s.m.Space = 3 := hk.dim.trans (hk.three SphereRecovery.turns_from_transitivity)
  rw [System.count,(PairTables.bitEquiv s.m.reduction.chart s.m.reduction.shape.2).finrank_eq,
    Module.finrank_prod,Module.finrank_self,dim] at count
  have eq : k = 3 := Nat.add_left_cancel count.symm
  subst k
  exact ⟨K,ball⟩

/-- The same measured preparations and tests have the qubit trace rule. -/
theorem bloch_ball_qubit :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      BitBall.Represents (O 2) K ∧ BitBall.QubitReadings (O 2) K := by
  obtain ⟨K,ball⟩ := three_dimensional_bit_ball O d a1 a4 a5 a6 a9 p distinct a7 a8
    a2 a3 cells a10 bitMotion a12 a13 omissions nested
  exact ⟨K,ball,ball.qubit⟩

open TwoBits

/-- A common chart for the two-bit probabilities. -/
def pairReadings (s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ) : Prop :=
    ∃ (K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : PairWigner.Chart), Coordinates s.model K ∧
      PairGates.Orientation J ∧ J '' s.model.states K = qubitPairs ∧
      ∀ f : Pair 2 →ᵃ[ℝ] ℝ, (∀ x ∈ s.model.states K, 0 ≤ f x ∧ f x ≤ 1) →
        ∃ E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, E.PosSemidef ∧
          (1 - E).PosSemidef ∧ ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
            X.trace = 1 → f (J.symm (blochPair X)) = (E * X).trace.re

/-- A11 on the pair supplies the additional paths. One orientation works
for all affine tests, and each test has one effect valid on every state. -/
theorem pair_trace_rule
    (pairMotion : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → A11 (PairOperators.linear (s.model.changes K))
        (s.model.states K) (fun _ => ())) :
    ∃ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O ∧ (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) ∧
      pairReadings O s := by
  refine Exists.elim apparatusExists (fun s data => ?_)
  refine ⟨s,data.1,data.2,?_⟩
  let inv := ObservableReconstruction.invariant s.ρ s.stable
  let _ := ObservableControls.compact s.ρ inv s.m.reduction.shape s.a10
  let _ := ObservableControls.topological_group s.ρ inv s.m.reduction.shape
  exact OperationalOdds.pair_readings s.model s.extend
    (fun K hk => PairOperators.paths s.model hk (fun _ => ()) (pairMotion s data.1 data.2 K hk))

end FiniteData
end
end FromAxioms
