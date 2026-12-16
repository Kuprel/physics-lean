import FromAxioms.FiniteClock
import FromAxioms.FiniteSources
import FromAxioms.ContinuousLift

/-!
# Schrödinger evolution of an observed finite system

Use the same laboratory identification for every interval. No matrix
representatives, continuity, generator or equation of motion are inputs.
-/
namespace FromAxioms
noncomputable section
open Matrix ModelOperations KadisonWigner StateCount QuantumTheory SourceNode
open Clock

namespace Clock
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  {N : ℕ} {D : ℝ → O.changesˣ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ

/-- One Hamiltonian in units with ℏ = 1, implementing the original
evolution between every pair of clock readings. -/
structure Solution (O : Operations V) (D : ℝ → O.changesˣ) (C : V →ₗ[ℝ] M)
    (W : ℝ → M) (H : M) : Prop where
  identifies : Identifies O C
  hermitian : H.IsHermitian
  continuous : Continuous W
  unitary : ∀ t, (W t)ᴴ * W t = 1
  group : ∀ s t, W (s + t) = W s * W t
  implements : ∀ a b, ∀ x ∈ O.states,
    C (operator O (interval D a b) x) = conjN (W (b - a)) (C x)
  equation : ∀ t i j, HasDerivAt (fun s => W s i j) ((-(Complex.I • H) * W t) i j) t

variable {C : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ} {W : ℝ → Matrix (Fin N) (Fin N) ℂ}
  {H : Matrix (Fin N) (Fin N) ℂ}

/-- The actual history from the reference preparation, even if D 0
is a nonidentity change. -/
theorem Solution.history (s : Solution O D C W H) (a b : ℝ) {x : V} (hx : x ∈ O.states) :
    C (operator O (D b) x) = conjN (W (b - a)) (C (operator O (D a) x)) := by
  rw [← s.implements a b _ (moves O (allowed _ _) hx)]
  rw [← carries D a b, map_mul]
  rfl

/-- The vector equation holds for every initial vector, with the same H. -/
theorem Solution.state (s : Solution O D C W H) (ψ : Fin N → ℂ) (t : ℝ) :
    HasDerivAt (fun u => W u *ᵥ ψ) (-(Complex.I • (H *ᵥ (W t *ᵥ ψ)))) t := by
  rw [← smul_mulVec, ← neg_mulVec, mulVec_mulVec]
  apply hasDerivAt_pi.mpr
  intro i
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (s.equation t i j).mul_const (ψ j))

/-- Representatives chosen separately at each time can be rephased
to the continuous group, without assuming a continuous choice. -/
theorem Solution.rephase (s : Solution O D C W H) (hn : 1 ≤ N) (U : ℝ → M)
    (hu : ∀ t, (U t)ᴴ * U t = 1)
    (acts : ∀ t, ∀ x ∈ O.states, C (operator O (interval D 0 t) x) = conjN (U t) (C x)) :
    ∃ z : ℝ → ℂ, (∀ t, ‖z t‖ = 1) ∧ ∀ t, W t = z t • U t := by
  have eq (t : ℝ) : Evolution.EqUpToPhase (W t) (U t) := by
    apply TimeReadout.phase ⟨0,hn⟩ (hu t)
    intro A hA
    obtain ⟨x,hx,rfl⟩ := s.identifies.states.surjOn hA
    simpa only [sub_zero, acts t x hx] using (s.implements 0 t x hx).symm
  unfold Evolution.EqUpToPhase at eq
  choose z norm same using eq
  exact ⟨z,norm,same⟩

end Clock

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)

/-- Apply the lift in the given coordinates. The probability law is
derived from A1, A9 and the finite clock comparison in A19. -/
theorem solve_clock {N : ℕ} (hn : 1 ≤ N) (a1 : A1.weighted O d) (a9 : A9.weighted O d)
    (D : ℝ → (O N).changesˣ) (a19 : A19.finiteClock (O N) D)
    (C : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (hc : Identifies (O N) C) :
    ∃ W H, Solution (O N) D C W H := by
  obtain ⟨shift,zero,law,prob⟩ := finite_clock_law O d a1 a9 D a19
  obtain ⟨W,H,herm,cont,unit,group,acts,der⟩ := ContinuousLift.hamiltonian hc hn
    (fun t => operator (O N) (interval D 0 t)) (fun _ => allowed _ _)
    (by intro x _; rw [zero, map_one]; rfl)
    (by intro s t x _; rw [law, map_mul]; rfl) prob
  refine ⟨W,H,hc,herm,cont,unit,group,?_,der⟩
  intro a b x hx
  have move : interval D a b = interval D 0 (b - a) := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using (shift a b (-a)).symm
  rw [move]
  exact acts _ _ hx

open Laboratory Reconstruction ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise

variable (a1 : A1.weighted O d) (a4 : A4.marginals O d)
    (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
    {n : ℕ} (p : Fin n → (O 2).effects) (distinct : A7.distinct O)
    (a7 : A7 (comparison O d a1 a4 a5 a6 a9) p)
    (a8 : A8 (comparison O d a1 a4 a5 a6 a9) p)
    (a2 : A2.inverse (O 4)) (a3 : ∀ n, 1 ≤ n → A3 (O n))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A6 (O (k*2)) (JointOutcomes.table (labs O d a1 a4 a5 a6 a9) hk (by decide) e f))
    (grouping : A6.complete O)
    (a10 : A10.centered O (reference O d a1 a4 a5 a6 a9 p distinct a7 a8))
    (bitMotion : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      observed m.D = O → A10.actual m ρ → A11 ρ m.reduction.states (fun _ => ()))
    (pairMotion : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → A11 (PairOperators.linear (s.model.changes K))
        (s.model.states K) (fun _ => ()))
    (a12 : A12 (O 2)) (a13 : A13.sites (tables (labs O d a1 a4 a5 a6 a9)) O)
    (a14 : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → ∀ J, PairGates.Orientation J →
        ⇑J '' s.model.states K = TwoBits.qubitPairs →
        A14 (tables s.m.L) (observed s.m.D)
          (SiteAxes.sites s.m.reduction.chart s.m.reduction.shape.2 K J)
          (s.model.changes K) J)
    (omissions : TestExtension.Subspaces O) (nested : A18.nested O)
    {N : ℕ} (hn : 1 ≤ N) (D : ℝ → (O N).changesˣ) (a19 : A19.finiteClock (O N) D)

include a2 a3 cells grouping a10 bitMotion pairMotion a12 a13 a14 omissions nested hn a19

/-- The numbered sources give Schrödinger evolution for all positive
finite sizes. The chart identifies the original states and tests. -/
theorem schrodinger_evolution :
    ∃ C W H, Solution (N := N) (O N) D C W H := by
  obtain ⟨C,hc⟩ := (finite_quantum_reconstruction O d a1 a4 a5 a6 a9 p distinct a7 a8
    a2 a3 cells grouping a10 bitMotion pairMotion a12 a13 a14 omissions nested).2 N hn
  exact ⟨C,solve_clock O d hn a1 a9 D a19 C hc⟩

/-- Even discontinuously chosen representatives admit one phase
correction at each time giving the exact continuous evolution. -/
theorem continuous_unitary_lift :
    ∃ C W H, Solution (N := N) (O N) D C W H ∧
    ∀ U : ℝ → Matrix (Fin N) (Fin N) ℂ, (∀ t, (U t)ᴴ * U t = 1) →
      (∀ t, ∀ x ∈ (O N).states, C (operator (O N) (interval D 0 t) x) = conjN (U t) (C x)) →
      ∃ z : ℝ → ℂ, (∀ t, ‖z t‖ = 1) ∧ ∀ t, W t = z t • U t := by
  obtain ⟨C,W,H,s⟩ := schrodinger_evolution O d a1 a4 a5 a6 a9 p distinct a7 a8
    a2 a3 cells grouping a10 bitMotion pairMotion a12 a13 a14 omissions nested hn D a19
  exact ⟨C,W,H,s,s.rephase hn⟩

end FiniteData
end
end FromAxioms
