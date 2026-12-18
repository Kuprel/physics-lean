import math.NoisyBell
import math.RankOneUpdates
import math.ContinuousLift
import physics.OperationalEntropy

/-!
# Experiments with the reconstructed preparations and changes

The two record writers illustrate the freedom to choose an instrument.
The original preparation on which they disagree comes from the same
coordinate map as the preparations on which we compare their odds.
-/
namespace Theory.LaboratoryDevices
open Matrix StateCount Reconstruction ModelOperations OperationalEntropy
  PartOnePremises Composite Measurement KadisonWigner
open scoped ComplexOrder
noncomputable section

variable {F : ℕ → System} {G H : Type*} [Group G] [Group H]
  (E : OperationalEntropy.Experiments F G H)
local notation "O" => observed E.m.D

theorem disturbance :
    ∃ L : (F 2).Space →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ, Identifies (O 2) L ∧
    ∃ P K : Bool → Matrix (Fin 2) (Fin 2) ℂ, Projective P ∧
      (writer P)ᴴ * writer P = 1 ∧ (writer K)ᴴ * writer K = 1 ∧
      (∀ x ∈ (O 2).states, ∀ i, ptraceA (record K (L x)) i i = ptraceA (record P (L x)) i i) ∧
      ∃ x ∈ (O 2).states, ptraceA (record P (L x)) true true = 1 ∧
        conditioned K (L x) true ≠ conditioned P (L x) true := by
  obtain ⟨L,h⟩ := coordinates E (show 1 ≤ 2 by decide)
  obtain ⟨P,K,hP,p,k,odds,X,hx,ht,one,diff⟩ := same_odds_different_states
  obtain ⟨x,s,rfl⟩ := h.states.surjOn (show X ∈ StateAutomorphisms.densities _ from ⟨hx,ht⟩)
  exact ⟨L,h,P,K,hP,p,k,fun x _ => odds (L x),x,s,one,diff⟩

open SharpInstrument QuantumChannels in
/-- These are all the matrix updates compatible with rank-one projective
statistics. Every choice of conditional outputs is possible as a matrix
instrument. Immediate repeatability is equivalent to the Lüders rule. -/
theorem updates {N : ℕ} (hn : 1 ≤ N) {I : Type*} [Fintype I]
    {P : I → Matrix (Fin N) (Fin N) ℂ} (project : Projective P) (rank : RankOne P) :
    let C := matrixChart E hn
    (∀ y : I → (F N).Space, (∀ i, y i ∈ (O N).states) →
      ∃ K : I → Fin N → Matrix (Fin N) (Fin N) ℂ, Sharp P K ∧
        ∀ i X, evolve (K i) X = (X * P i).trace • C (y i)) ∧
    ∀ {J : Type*} [Fintype J] (K : I → J → Matrix (Fin N) (Fin N) ℂ), Sharp P K →
      (∀ i, ∃ y ∈ (O N).states, ∀ X, evolve (K i) X = (X * P i).trace • C y) ∧
      (Repeatable P K ↔ ∀ i X, evolve (K i) X = P i * X * P i) := by
  intro C
  have chart := chart_ok E hn
  constructor
  · intro y hy
    exact prescribe rank (fun i => C (y i)) (fun i => chart.states.mapsTo (hy i))
  · intro J _ K sharp
    refine ⟨fun i => ?_,rank_one_repeatable project rank sharp⟩
    obtain ⟨st,formula⟩ := rank_one_update project rank sharp i
    obtain ⟨y,hy,eq⟩ := chart.states.surjOn st
    exact ⟨y,hy,fun X => by rw [formula]; exact congrArg ((X * P i).trace • ·) eq.symm⟩

open NoisyBell in
/-- The prescribed settings are optimal throughout the violation range.
The threshold holds against all binary observables on one prepared pair. -/
theorem noisy (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ x ∈ (O 4).states,
      let X := label (finProdFinEquiv (m := 2) (n := 2))
        (matrixChart E (show 1 ≤ 4 by decide) x)
      X = NoisyBell.state v ∧ |(X * settings).trace.re| = 2 * √2 * v ∧
      (2 < |(X * settings).trace.re| ↔ 1 / √2 < v) ∧
      IsGreatest (BinaryCHSH.scores X) (max 2 (2 * √2 * v)) ∧
      ((∃ s ∈ BinaryCHSH.scores X, 2 < s) ↔ 1 / √2 < v) ∧
      (max 0 (2*√2*v - 2))^2 ≤ 16 * min (ConditionalInformation.mutualInformation 1 X)
        (Shannon.shannon 1 (Dephasing.populations X) - Shannon.vonNeumann 1 X) := by
  obtain ⟨x,hx,eq⟩ := prepare E (show 1 ≤ 4 by decide)
    (finProdFinEquiv (m := 2) (n := 2)) (Y := NoisyBell.state v) (density v hv hv')
  refine ⟨x,hx,?_⟩
  dsimp only
  rw [eq]
  obtain ⟨best,iff⟩ := BinaryCHSH.noisy hv hv'
  exact ⟨rfl,magnitude v hv,violation v hv,best,iff,BellInformation.noisy_cost hv hv'⟩

open BellInformation ConditionalInformation Shannon in
/-- The very same family of charts has a universal CHSH bound and attains
it at visibility one. At every other visibility it realizes a noisy singlet
whose optimum includes biased and unsharp binary measurements. -/
theorem chsh_optimum :
    (∀ {N : ℕ} (hn : 1 ≤ N) (x : (F N).Space), x ∈ (O N).states →
      ∀ {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (e : A × B ≃ Fin N) {a b : Matrix A A ℂ} {u v : Matrix B B ℂ},
        Binary a → Binary b → Binary u → Binary v →
        let Y := label e (matrixChart E hn x)
        let X := settings a b u v
        |(Y * X).trace.re| ≤ 2 * √2 ∧ (Y * X).trace.im = 0 ∧
        excess Y X ^ 2 ≤ 16 * mutualInformation 1 Y ∧
        excess Y X ^ 2 ≤ 16 * (shannon 1 (Dephasing.populations Y) - vonNeumann 1 Y)) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ x ∈ (O 4).states,
      let Y := label (finProdFinEquiv (m := 2) (n := 2))
        (matrixChart E (show 1 ≤ 4 by decide) x)
      Y = NoisyBell.state t ∧ IsGreatest (BinaryCHSH.scores Y) (max 2 (2 * √2 * t)) ∧
        ((∃ s ∈ BinaryCHSH.scores Y, 2 < s) ↔ 1 / √2 < t) := by
  constructor
  · intro N hn x hx A B _ _ _ _ e a b u v ha hb hu hv
    exact OperationalEntropy.chsh E hn x hx e ha hb hu hv
  · intro t lo hi
    obtain ⟨x,hx,eq,_,_,best,iff,_⟩ := noisy E t lo hi
    exact ⟨x,hx,eq,best,iff⟩

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The group law is deduced from composition and frame symmetry. Only the laboratory
readings have to vary continuously. -/
theorem lift (hn : 1 ≤ N) (g : ℝ → ℝ → Module.End ℝ (F N).Space)
    (legal : ∀ t, g 0 t ∈ (O N).changes)
    (zero : ∀ x ∈ (O N).states, g 0 0 x = x)
    (comp : ∀ a b c, g b c * g a b = g a c) (s1 : TimeShift g)
    (prob : ∀ x ∈ (O N).states, ∀ e ∈ (O N).effects, Continuous fun t => e (g 0 t x)) :
    ∃ C : (F N).Space →ₗ[ℝ] Mat, Identifies (O N) C ∧
    ∃ (W : ℝ → Mat) (D : Mat), D.IsHermitian ∧ Continuous W ∧
      (∀ t, (W t)ᴴ * W t = 1) ∧ (∀ s t, W (s+t) = W s * W t) ∧
      (∀ t, ∀ x ∈ (O N).states, C (g 0 t x) = conjN (W t) (C x)) ∧
      ∀ t i j, HasDerivAt (fun s => W s i j) ((-(Complex.I • D) * W t) i j) t := by
  obtain ⟨C,h⟩ := coordinates E hn
  refine ⟨C,h,ContinuousLift.hamiltonian h hn (g 0) legal zero ?_ prob⟩
  intro s t x _
  rw [group_law_of_TimeShift g comp s1]
  rfl

end
end Theory.LaboratoryDevices
