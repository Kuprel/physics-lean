import math.BellManyCopies
import math.Locc
import math.QuantumChannels
import math.RelativeEntropy
import math.Universal
import math.UnsolvedTargets
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Vienna list of open quantum problems

One statement for each of the 29 problems that the IQOQI Vienna list still shows as open
(https://oqp.iqoqi.oeaw.ac.at), in the order in which a proof looks most reachable. Nothing is
proved or assumed here: every problem is a proposition, and the file has no axioms.

A problem that asks for a formula or a table takes the proposed answer as an argument. Such a
statement also holds when the answer is the question itself, for example when the table `answer n D`
is `absolutelyMaximallyEntangled n D`. So a proof solves the problem only if the answer is an
explicit formula, table or list.

"Claimed" means that a proof or counterexample is public but not refereed. The status lines are
from 24 December 2026 and follow the Open Quantum Problems catalogue (OQM), whose number is in
brackets.

* Answered with a proof in Lean that is not refereed: 12 and 47, in the repositories
  https://github.com/Kuprel/oqm-n16 and https://github.com/Kuprel/oqm-e18.
* Open: 1, 26, 35, 46, 44, 48, 8, 45, and 32 (item J), 15 and 13, which have been tried here.
* Settled or claimed elsewhere, still open on the list: 2, 14, 16, 20, 23, 24, 25, 27, 29, 31, 34,
  36, 38, 40, 42, 43. A special case of 2 is U3 of `UnsolvedTargets`.
-/

open Theory UnsolvedTargets Matrix Set Filter MeasureTheory
open scoped Kronecker ComplexOrder FourierTransform SchwartzMap
noncomputable section
namespace ViennaTargets

/-! ## Shared definitions -/

/-- An operator that can be one outcome of a measurement. -/
def effect {ι : Type} [Fintype ι] [DecidableEq ι] (E : Mat ι) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- Two states at trace distance at most `ε`: no yes/no measurement separates them by more. -/
def close {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ) (ρ σ : Mat ι) : Prop :=
  ∀ E : Mat ι, effect E → |(E * (ρ - σ)).trace.re| ≤ ε

def PPT {A B : Type} (ρ : Mat (A × B)) : Prop := (BellSigns.partialB ρ).PosSemidef

/-- Copies of a bipartite state, regrouped by laboratory. -/
def copiesOf {A B : Type} (ρ : Mat (A × B)) (n : ℕ) : Mat ((Fin n → A) × (Fin n → B)) :=
  Matrix.of fun i j => ∏ r, ρ (i.1 r, i.2 r) (j.1 r, j.2 r)

def maxEntangled (d : ℕ) : Mat (Fin d × Fin d) :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then (d : ℂ)⁻¹ else 0

/-- The dimension of `⌊r n⌋` qubits. -/
def blockDim (r : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊r * n⌋₊

/-! ### Bell scenarios with `N` parties, `M` settings and `K` outcomes -/

/-- `T a x` is the chance of the outcomes `a` at the settings `x`. -/
abbrev Table (N M K : ℕ) := (Fin N → Fin K) → (Fin N → Fin M) → ℝ

/-- Each party answers each setting with a fixed outcome. -/
abbrev Plan (N M K : ℕ) := Fin N → Fin M → Fin K

/-- The inequality `score f.1 T ≤ f.2`. -/
abbrev Inequality (N M K : ℕ) := Table N M K × ℝ

variable {N M K : ℕ}

def planTable (s : Plan N M K) : Table N M K :=
  fun a x => if ∀ i, a i = s i (x i) then 1 else 0

def score (I T : Table N M K) : ℝ := ∑ a, ∑ x, I a x * T a x

/-- The fixed plans that saturate an inequality. They determine a facet. -/
def saturating (f : Inequality N M K) : Set (Plan N M K) :=
  {s | score f.1 (planTable s) = f.2}

/-- A facet of the local polytope, whose vertices are the tables of fixed plans. -/
def facet (f : Inequality N M K) : Prop :=
  (∀ s, score f.1 (planTable s) ≤ f.2) ∧ (saturating f).Nonempty ∧
  Module.finrank ℝ (vectorSpan ℝ (planTable '' saturating f)) + 1 =
    Module.finrank ℝ (vectorSpan ℝ (range (planTable (N := N) (M := M) (K := K))))

def noSignalling (T : Table N M K) : Prop :=
  (∀ a x, 0 ≤ T a x) ∧ (∀ x, ∑ a, T a x = 1) ∧
  ∀ (i : Fin N) (a : Fin N → Fin K) (x x' : Fin N → Fin M), (∀ j, j ≠ i → x j = x' j) →
    ∑ b, T (Function.update a i b) x = ∑ b, T (Function.update a i b) x'

/-- A facet that does not follow from positivity and no-signalling. -/
def proper (f : Inequality N M K) : Prop :=
  facet f ∧ ∃ T, noSignalling T ∧ f.2 < score f.1 T

/-- Tables of a finite-dimensional state with local measurements. One local dimension is enough,
since smaller systems embed in larger ones. -/
def quantum (T : Table N M K) : Prop :=
  ∃ (d : ℕ) (ρ : Mat (Fin N → Fin d)) (E : Fin N → Fin M → Fin K → Mat (Fin d)),
    density ρ ∧ (∀ i x, povm (E i x)) ∧
    ∀ a x, (T a x : ℂ) =
      (ρ * Matrix.of fun s t : Fin N → Fin d => ∏ i, E i (x i) (a i) (s i) (t i)).trace

/-! ### Computation on bit strings -/

def unary (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Computable by a Turing machine in polynomial time, with the output written by `code`. -/
def polyTime {β : Type} (code : β → List Bool) (f : List Bool → β) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) code f)

/-! ## 1. Vienna 12 (OQM N16): long-range Bell violation in the vacuum -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Smearing functions for the field and its momentum at time zero. -/
abbrev Smearing := 𝓢(E3, ℝ) × 𝓢(E3, ℝ)

/-- The energy at wave vector `ξ`. Mathlib's Fourier transform uses `exp(-2πi x·ξ)`. -/
def energy (m : ℝ) (ξ : E3) : ℝ := √(m^2 + (2 * Real.pi * ‖ξ‖)^2)

/-- The free scalar field of mass `m` in its vacuum. `W (f,g)` is `exp(i(φ(f) + π(g)))`. These
data fix the representation up to a unitary. -/
structure FreeVacuum (m : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  W : Smearing → H →L[ℂ] H
  Ω : H
  star_W : ∀ u, star (W u) = W (-u)
  mul_W : ∀ u v, W u * W v =
    Complex.exp (-(Complex.I / 2) * ((∫ x, u.1 x * v.2 x) - ∫ x, u.2 x * v.1 x : ℝ)) • W (u + v)
  vacuum : ∀ u, inner ℂ Ω (W u Ω) = Complex.exp (-(1/4 : ℝ) *
    (∫ ξ, ‖𝓕 (fun x => (u.1 x : ℂ)) ξ‖^2 / energy m ξ +
      energy m ξ * ‖𝓕 (fun x => (u.2 x : ℂ)) ξ‖^2 : ℝ))
  cyclic : (Submodule.span ℂ (range fun u => W u Ω)).topologicalClosure = ⊤

/-- The von Neumann algebra of the fields smeared inside `R`. -/
def FreeVacuum.region {m : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : FreeVacuum m H) (R : Set E3) : Set (H →L[ℂ] H) :=
  Set.centralizer (Set.centralizer
    {T | ∃ u : Smearing, tsupport u.1 ⊆ R ∧ tsupport u.2 ⊆ R ∧ T = F.W u})

-- Vienna 12
/-- At every distance `L` some two bounded regions at least `L` apart violate the CHSH inequality.
The regions may grow with `L`. For two fixed shapes moved apart, a claimed result says that the
violation stops at a finite distance. The answer is yes. The repository oqm-n16 proves it in Lean
for two wedges at any distance and for two double cones that are large enough. -/
def vacuumBell : Prop :=
  ∀ (m : ℝ), 0 < m → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : FreeVacuum m H) (L : ℝ), 0 < L →
    ∃ R S : Set E3, IsOpen R ∧ IsOpen S ∧ Bornology.IsBounded R ∧ Bornology.IsBounded S ∧
      (∀ x ∈ R, ∀ y ∈ S, L ≤ dist x y) ∧
      ∃ A : Fin 2 → H →L[ℂ] H, ∃ B : Fin 2 → H →L[ℂ] H,
        (∀ i, A i ∈ F.region R ∧ IsSelfAdjoint (A i) ∧ ‖A i‖ ≤ 1) ∧
        (∀ j, B j ∈ F.region S ∧ IsSelfAdjoint (B j) ∧ ‖B j‖ ≤ 1) ∧
        2 < (inner ℂ F.Ω ((A 0 * (B 0 + B 1) + A 1 * (B 0 - B 1)) F.Ω)).re

/-! ## 2. Vienna 1 (OQM N15): all the Bell inequalities -/

/-- Exchange the parties, the settings of each party and the outcomes of each setting. -/
def relabel (π : Equiv.Perm (Fin N)) (σ : Fin N → Equiv.Perm (Fin M))
    (τ : Fin N → Fin M → Equiv.Perm (Fin K)) (s : Plan N M K) : Plan N M K :=
  fun i x => τ i x (s (π i) (σ i x))

/-- `L` lists every facet of one scenario, up to relabelling. -/
def completeFacets (L : List (Inequality N M K)) : Prop :=
  (∀ f ∈ L, facet f) ∧ ∀ g : Inequality N M K, facet g → ∃ f ∈ L, ∃ π σ τ,
    ∀ s, relabel π σ τ s ∈ saturating f ↔ s ∈ saturating g

-- Vienna 1
/-- Supply the lists. This holds for a list found by brute force: take the hyperplane through every
set of deterministic plans and keep those that are facets. The Vienna page names this method and
expects it to fail in practice. It asks for complete lists in further small scenarios, which is
`completeFacets` at one `(N, M, K)`, for efficient generation and for infinite families. Open in
this sense. -/
def allBellInequalities (L : ∀ N M K : ℕ, List (Inequality N M K)) : Prop :=
  ∀ N M K, completeFacets (L N M K)

/-! ## 3. Vienna 26 (OQM N17): does quantum theory violate every proper Bell inequality? -/

-- Vienna 26, part B
/-- Two parties. For three or more parties the answer is known to be no, and part A of the problem
is solved. Open. -/
def everyProperInequalityViolated : Prop :=
  ∀ (M K : ℕ) (f : Inequality 2 M K), proper f → ∃ T, quantum T ∧ f.2 < score f.1 T

/-! ## 4. Vienna 35 (OQM E14): absolutely maximally entangled states -/

/-- `n` systems with `D` levels, and every reduction to at most half of them maximally mixed. The
sum runs over all `n` labels, so it is `D ^ S.card` times the reduced matrix on `S`. The case
`S = ∅` is normalisation. -/
def absolutelyMaximallyEntangled (n D : ℕ) : Prop :=
  ∃ ψ : (Fin n → Fin D) → ℂ, ∀ S : Finset (Fin n), 2 * S.card ≤ n → ∀ a b : Fin n → Fin D,
    ∑ e, ψ (S.piecewise a e) * star (ψ (S.piecewise b e)) = if ∀ i ∈ S, a i = b i then 1 else 0

-- Vienna 35
/-- Supply the table of all `n` and `D`. Open. -/
def ameTable (answer : ℕ → ℕ → Prop) : Prop :=
  ∀ n D, 2 ≤ n → 2 ≤ D → (absolutelyMaximallyEntangled n D ↔ answer n D)

/-- The first undecided case: eight systems with four levels. Other undecided cases are (8,6),
(8,10), (10,6), (10,10), (11,3), (11,6), (12,6) and (12,10). -/
def ameEightFour : Prop := absolutelyMaximallyEntangled 8 4

/-! ## 5. Vienna 46 (near OQM O6): the cost of Gibbs-preserving maps -/

/-- The thermal state at inverse temperature one. -/
def gibbs {ι : Type} [Fintype ι] [DecidableEq ι] (H : Mat ι) : Mat ι :=
  (NormedSpace.exp (-H)).trace⁻¹ • NormedSpace.exp (-H)

/-- The resource `τ` with Hamiltonian `HR`, a thermal bath and an energy-conserving unitary carry
out `Φ` up to `ε`, also on a part of a larger system. -/
def implements {n r : ℕ} (H : Mat (Fin n)) (Φ : Mat (Fin n) →ₗ[ℂ] Mat (Fin n)) (ε : ℝ)
    (HR τ : Mat (Fin r)) : Prop :=
  ∃ (b : ℕ) (HB : Mat (Fin b)) (V : Mat (Fin n × (Fin b × Fin r))),
    HB.IsHermitian ∧ Vᴴ * V = 1 ∧
    Commute V (H ⊗ₖ 1 + 1 ⊗ₖ (HB ⊗ₖ 1 + 1 ⊗ₖ HR)) ∧
    ∀ (s : ℕ) (ρ : Mat (Fin s × Fin n)), density ρ →
      close ε (QuantumChannels.amplify Φ ρ) (Matrix.of fun i j => ∑ e,
        (V * (ρ.submatrix (Prod.mk i.1) (Prod.mk j.1) ⊗ₖ (gibbs HB ⊗ₖ τ)) * Vᴴ) (i.2, e) (j.2, e))

/-- The least free energy of a sufficient resource, in units of the temperature. -/
def gibbsCost {n : ℕ} (H : Mat (Fin n)) (Φ : Mat (Fin n) →ₗ[ℂ] Mat (Fin n)) (ε : ℝ) : EReal :=
  sInf {c | ∃ (r : ℕ) (HR τ : Mat (Fin r)), HR.IsHermitian ∧ density τ ∧
    implements H Φ ε HR τ ∧ c = RelativeEntropy.relativeEntropy τ (gibbs HR)}

-- Vienna 46
/-- Supply an explicit formula. The Vienna page leaves the measure of resources open; free energy
is the choice made here, and it counts work and coherence together. Open. -/
def gibbsPreservingCost
    (cost : ∀ n : ℕ, Mat (Fin n) → (Mat (Fin n) →ₗ[ℂ] Mat (Fin n)) → ℝ → EReal) : Prop :=
  ∀ (n : ℕ) (H : Mat (Fin n)) (Φ : Mat (Fin n) →ₗ[ℂ] Mat (Fin n)) (ε : ℝ), H.IsHermitian →
    QuantumChannels.IsChannel Φ → Φ (gibbs H) = gibbs H → 0 < ε → cost n H Φ ε = gibbsCost H Φ ε

/-! ## 6. Vienna 44 (near OQM E3): the complexity of separability -/

/-- A matrix on two `d`-level systems with entries `(re + i im) / q`. -/
structure MatrixInput where
  d : ℕ
  q : ℕ
  re : Fin d → Fin d → Fin d → Fin d → ℤ
  im : Fin d → Fin d → Fin d → Fin d → ℤ

def MatrixInput.state (x : MatrixInput) : Mat (Fin x.d × Fin x.d) :=
  Matrix.of fun i j =>
    ((x.re i.1 i.2 j.1 j.2 : ℂ) + Complex.I * (x.im i.1 i.2 j.1 j.2 : ℂ)) / (x.q : ℂ)

def signed (z : ℤ) : List Bool := decide (0 ≤ z) :: unary z.natAbs

def MatrixInput.code (x : MatrixInput) : List Bool :=
  let all := List.finRange x.d
  unary x.d ++ unary x.q ++ all.flatMap fun a => all.flatMap fun b =>
    all.flatMap fun a' => all.flatMap fun b' =>
      signed (x.re a b a' b') ++ signed (x.im a b a' b')

-- Vienna 44
/-- For each fixed `ε`, time `d ^ O(log d)` is enough to tell separable states from states at trace
distance more than `ε` from all of them. The page asks for the complexity in general and names
this as the case that would bound QMA(2). Entries are in unary, which is harmless because for a
fixed `ε` it is enough to round to denominators polynomial in `d`. Open. -/
def separabilityQuasiPolynomial : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (f : List Bool → Bool) (c : ℕ)
    (T : Turing.TM2ComputableInTime (id : List Bool → List Bool) Computability.encodeBool f),
    (∀ n, T.time n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 2)) ∧
    ∀ x : MatrixInput, density x.state →
      (Locc.Separable x.state → f x.code = true) ∧
      ((∀ σ, density σ → Locc.Separable σ → ¬ close ε x.state σ) → f x.code = false)

/-! ## 7. Vienna 48 (OQM E22): the entanglement cost of `f`-routing -/

/-- Kraus operators within `ε` of the identity channel in the diamond norm. -/
def nearIdentity {κ q : Type} [Fintype κ] [Fintype q] [DecidableEq q] (ε : ℝ)
    (V : κ → Mat q) : Prop :=
  ∀ (r : ℕ) (φ : Mat (q × Fin r)), density φ →
    close (ε / 2) (∑ i, (V i ⊗ₖ (1 : Mat (Fin r))) * φ * (V i ⊗ₖ (1 : Mat (Fin r)))ᴴ) φ

/-- One round. Alice holds the input `x`, the qubit and half of `ψ`; she keeps `a₀` and sends `a₁`.
Bob holds `y` and the other half; he keeps `b₀` and sends `b₁`. Then each acts once more. The first
operations are isometries, since an environment can be kept. -/
structure Routing (n d : ℕ) where
  (a₀ a₁ b₀ b₁ k l : ℕ)
  ψ : Fin d × Fin d → ℂ
  first : (Fin n → Bool) → Matrix (Fin a₀ × Fin a₁) (Fin 2 × Fin d) ℂ
  second : (Fin n → Bool) → Matrix (Fin b₀ × Fin b₁) (Fin d) ℂ
  alice : (Fin n → Bool) → Fin k → Matrix (Fin 2) (Fin a₀ × Fin b₁) ℂ
  bob : (Fin n → Bool) → Fin l → Matrix (Fin 2) (Fin b₀ × Fin a₁) ℂ
  unit : ∑ i, ‖ψ i‖^2 = 1
  first_iso : ∀ x, (first x)ᴴ * first x = 1
  second_iso : ∀ y, (second y)ᴴ * second y = 1
  alice_tp : ∀ x, ∑ i, (alice x i)ᴴ * alice x i = 1
  bob_tp : ∀ y, ∑ i, (bob y i)ᴴ * bob y i = 1

/-- The channel from the qubit to Alice's output, with Bob's part and her message discarded. -/
def Routing.toAlice {n d : ℕ} (P : Routing n d) (x y : Fin n → Bool)
    (i : Fin P.k × Fin P.a₁ × Fin P.b₀) : Mat (Fin 2) :=
  Matrix.of fun q' q => ∑ a₀, ∑ b₁, ∑ a, ∑ b, P.alice x i.1 q' (a₀, b₁) *
    P.first x (a₀, i.2.1) (q, a) * P.second y (i.2.2, b₁) b * P.ψ (a, b)

/-- The channel from the qubit to Bob's output. -/
def Routing.toBob {n d : ℕ} (P : Routing n d) (x y : Fin n → Bool)
    (i : Fin P.l × Fin P.a₀ × Fin P.b₁) : Mat (Fin 2) :=
  Matrix.of fun q' q => ∑ b₀, ∑ a₁, ∑ a, ∑ b, P.bob y i.1 q' (b₀, a₁) *
    P.first x (i.2.1, a₁) (q, a) * P.second y (b₀, i.2.2) b * P.ψ (a, b)

-- Vienna 48
/-- An explicit family of functions whose routing needs polynomially many shared qubits, at one
fixed error. "Explicit" is read as computable in polynomial time. Open. -/
def routingLowerBound : Prop :=
  ∃ f : List Bool → Bool, polyTime Computability.encodeBool f ∧
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (d : ℕ) (P : Routing n d),
      (∀ x y, if f (List.ofFn x ++ List.ofFn y) then nearIdentity ε (P.toBob x y)
        else nearIdentity ε (P.toAlice x y)) →
      (n : ℝ) ^ c ≤ Real.logb 2 d

/-! ## 8. Vienna 8: a two-qubit formula for the relative entropy of entanglement -/

/-- Closed expressions in the entries of a two-qubit density matrix. -/
inductive Formula
  | const (q : ℚ)
  | entry (i j : Fin 2 × Fin 2)
  | conj (e : Formula)
  | norm (e : Formula)
  | add (e f : Formula)
  | mul (e f : Formula)
  | power (e : Formula) (q : ℚ)
  | exp (e : Formula)
  | log (e : Formula)

def Formula.eval (ρ : Mat (Fin 2 × Fin 2)) : Formula → ℂ
  | const q => (q : ℂ)
  | entry i j => ρ i j
  | conj e => star (e.eval ρ)
  | norm e => (‖e.eval ρ‖ : ℂ)
  | add e f => e.eval ρ + f.eval ρ
  | mul e f => e.eval ρ * f.eval ρ
  | power e q => e.eval ρ ^ (q : ℂ)
  | exp e => Complex.exp (e.eval ρ)
  | log e => Complex.log (e.eval ρ)

-- Vienna 8
/-- One closed expression gives the relative entropy of entanglement of every two-qubit state, in
nats. "Closed" is read as built from the entries by arithmetic, rational powers, absolute values,
exponentials and logarithms, which allows eigenvalues and case distinctions. Separable and PPT
states agree for two qubits. Open. -/
def relativeEntropyFormula : Prop :=
  ∃ F : Formula, ∀ ρ : Mat (Fin 2 × Fin 2), density ρ →
    (((F.eval ρ).re : ℝ) : EReal) =
      ⨅ σ ∈ {σ : Mat (Fin 2 × Fin 2) | density σ ∧ Locc.Separable σ},
        RelativeEntropy.relativeEntropy ρ σ

/-! ## 9. Vienna 45 (OQM A19): classical verification of quantum computation -/

inductive Gate
  | not (i : ℕ)
  | hadamard (i : ℕ)
  | toffoli (i j k : ℕ)

def Gate.code : Gate → List Bool
  | not i => [false, false] ++ unary i
  | hadamard i => [false, true] ++ unary i
  | toffoli i j k => [true, true] ++ unary i ++ unary j ++ unary k

def circuitCode (C : List Gate) : List Bool := C.flatMap Gate.code

/-- The amplitudes of `w` qubits. -/
abbrev Wires (w : ℕ) := (Fin w → Bool) → ℂ

/-- A gate that names a missing wire, or a target among its controls, does nothing. -/
def Gate.act {w : ℕ} : Gate → Wires w → Wires w
  | not i, ψ => fun s => if h : i < w then ψ (Function.update s ⟨i, h⟩ (!s ⟨i, h⟩)) else ψ s
  | hadamard i, ψ => fun s => if h : i < w then
      (ψ (Function.update s ⟨i, h⟩ false) +
        (if s ⟨i, h⟩ then -1 else 1) * ψ (Function.update s ⟨i, h⟩ true)) / (√2 : ℝ) else ψ s
  | toffoli i j k, ψ => fun s => if h : i < w ∧ j < w ∧ k < w ∧ i ≠ k ∧ j ≠ k then
      ψ (Function.update s ⟨k, h.2.2.1⟩
        (xor (s ⟨k, h.2.2.1⟩) (s ⟨i, h.1⟩ && s ⟨j, h.2.1⟩))) else ψ s

def runCircuit {w : ℕ} (C : List Gate) (ψ : Wires w) : Wires w := C.foldl (fun φ g => g.act φ) ψ

def blank (w : ℕ) : Wires w := fun s => if s = fun _ => false then 1 else 0

/-- Decided with error at most one third by circuits that a classical machine writes down in
polynomial time. The first qubit is the answer. -/
def BQP (L : Set (List Bool)) : Prop :=
  ∃ (w : Polynomial ℕ) (G : List Bool → List Gate), polyTime circuitCode G ∧ ∀ x : List Bool,
    let ψ := runCircuit (G x) (blank (w.eval x.length + 1))
    let p := ∑ s with s 0 = true, ‖ψ s‖^2
    (x ∈ L → 2/3 ≤ p) ∧ (x ∉ L → p ≤ 1/3)

/-- Several bit strings in one, each bit after a mark. -/
def pack (xs : List (List Bool)) : List Bool :=
  xs.flatMap fun l => (l.flatMap fun b => [true, b]) ++ [false]

/-- The questions and answers after `t` rounds against a prover of unlimited power. The verifier
sends one bit computed from the input, its coins and the answers so far. -/
def talk (V : List Bool → Bool) (P : List Bool → Bool) (x r : List Bool) :
    ℕ → List Bool × List Bool
  | 0 => ([], [])
  | t + 1 =>
    let h := talk V P x r t
    let q := h.1 ++ [V (pack [x, r, h.2])]
    (q, h.2 ++ [P q])

/-- The questions and the prover's memory after `t` rounds with a quantum prover, on the branch
where its answers are `p`. The squared norm of the memory is the chance of that branch. In each
round the prover runs a circuit on its memory and measures the first qubit. -/
def quantumTalk {w : ℕ} (V : List Bool → Bool) (G : List Bool → List Gate) (x r : List Bool)
    (p : ℕ → Bool) : ℕ → List Bool × Wires (w + 1)
  | 0 => ([], blank (w + 1))
  | t + 1 =>
    let h := quantumTalk V G x r p t
    let q := h.1 ++ [V (pack [x, r, (List.range t).map p])]
    (q, fun s => if s 0 = p t then runCircuit (G (pack [x, q])) h.2 s else 0)

/-- `T` rounds and `R` coins for a classical polynomial-time verifier `V`. A polynomial-time quantum
prover convinces it on `L`, and no prover does outside `L`. -/
def classicallyVerifiable (L : Set (List Bool)) : Prop :=
  ∃ (T R w : Polynomial ℕ) (V : List Bool → Bool) (G : List Bool → List Gate),
    polyTime Computability.encodeBool V ∧ polyTime circuitCode G ∧ ∀ x : List Bool,
      let t := T.eval x.length
      let k := R.eval x.length
      (x ∈ L → 2/3 * (2 : ℝ)^k ≤ ∑ r : Fin k → Bool, ∑ p : Fin t → Bool,
        if V (pack [x, List.ofFn r, List.ofFn p]) then
          ∑ s, ‖(quantumTalk (w := w.eval x.length) V G x (List.ofFn r)
            (fun i => if h : i < t then p ⟨i, h⟩ else false) t).2 s‖^2 else 0) ∧
      (x ∉ L → ∀ P : List Bool → Bool, (∑ r : Fin k → Bool,
        if V (pack [x, List.ofFn r, (talk V P x (List.ofFn r) t).2]) then (1 : ℝ) else 0) ≤
          1/3 * (2 : ℝ)^k)

-- Vienna 45
/-- Every language in BQP has such a protocol, with no cryptographic assumption. Single-bit
messages lose nothing, since longer ones can be sent bit by bit. Open. -/
def quantumProverInteractiveProofs : Prop :=
  ∀ L : Set (List Bool), BQP L → classicallyVerifiable L

/-! ## 10. Vienna 32 (item J is OQM N18): many questions about Bell inequalities

Items B, D, E, F, G, H and I are solved, and so is the first half of A. Items J and L are stated
below. The second half of A (hidden nonlocality that needs a sequence of filters), C and K
(find useful inequalities) and M (key from every nonlocal correlation) are not: the page does not
fix the model or say what would count as an answer. -/

/-- The pure state `√p |00⟩ + √(1-p) |11⟩`. -/
def partialPair (p : ℝ) : Mat (Fin 2 × Fin 2) :=
  let ψ : Fin 2 × Fin 2 → ℂ := fun i => if i = (0, 0) then (√p : ℝ) else
    if i = (1, 1) then (√(1 - p) : ℝ) else 0
  vecMulVec ψ (star ψ)

-- Vienna 32, item J
/-- A Bell inequality that holds for every table made with shared randomness and one bit sent in
either direction, and that some partially entangled pair violates. N18 asks for the opposite: that
one bit from Alice to Bob reproduces all projective measurements for every `p`. Our N18 project
proves that for `0.53 ≤ p`, so for projective measurements a violation needs `p < 0.53`. Open. -/
def oneBitInequality : Prop :=
  ∃ (X Y A B : ℕ) (I : Fin X → Fin Y → Fin A → Fin B → ℝ) (c : ℝ),
    (∀ (a : Fin X → Fin A) (m : Fin X → Bool) (b : Bool → Fin Y → Fin B),
      ∑ x, ∑ y, I x y (a x) (b (m x) y) ≤ c) ∧
    (∀ (a : Bool → Fin X → Fin A) (m : Fin Y → Bool) (b : Fin Y → Fin B),
      ∑ x, ∑ y, I x y (a (m y) x) (b y) ≤ c) ∧
    ∃ p : ℝ, 1/2 < p ∧ p < 1 ∧
      ∃ (E : Fin X → Fin A → Mat (Fin 2)) (F : Fin Y → Fin B → Mat (Fin 2)),
        (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
        c < ∑ x, ∑ y, ∑ a, ∑ b, I x y a b * (partialPair p * (E x a ⊗ₖ F y b)).trace.re

/-- A projective measurement of a qubit, as two orthogonal projections of rank one. -/
def qubitTest (E : Bool → Mat (Fin 2)) : Prop :=
  (∀ a, (E a).IsHermitian ∧ E a * E a = E a ∧ (E a).trace = 1) ∧ E true + E false = 1

-- Vienna 32, item L
/-- A no-signalling box with finitely many inputs and outputs that, with shared randomness,
reproduces all projective measurements on some partially entangled pair. Several uses of a smaller
box count as one use of a larger box. Open. -/
def finiteBoxSimulation : Prop :=
  ∃ (X Y A B : ℕ) (box : Fin X → Fin Y → Fin A → Fin B → ℝ),
    (∀ x y a b, 0 ≤ box x y a b) ∧ (∀ x y, ∑ a, ∑ b, box x y a b = 1) ∧
    (∀ x y y' a, ∑ b, box x y a b = ∑ b, box x y' a b) ∧
    (∀ x x' y b, ∑ a, box x y a b = ∑ a, box x' y a b) ∧
    ∃ p : ℝ, 1/2 < p ∧ p < 1 ∧
      ∃ (Seed : Type) (_ : MeasurableSpace Seed) (μ : Measure Seed) (_ : IsProbabilityMeasure μ)
        (inA : (Bool → Mat (Fin 2)) → Seed → Fin X) (inB : (Bool → Mat (Fin 2)) → Seed → Fin Y)
        (outA : (Bool → Mat (Fin 2)) → Seed → Fin A → Bool)
        (outB : (Bool → Mat (Fin 2)) → Seed → Fin B → Bool),
        (∀ E, Measurable (inA E)) ∧ (∀ F, Measurable (inB F)) ∧
        (∀ E a, Measurable fun s => outA E s a) ∧ (∀ F b, Measurable fun s => outB F s b) ∧
        ∀ E F, qubitTest E → qubitTest F → ∀ a b,
          (partialPair p * (E a ⊗ₖ F b)).trace.re =
            ∫ s, ∑ i, ∑ j, if outA E s i = a ∧ outB F s j = b then
              box (inA E s) (inB F s) i j else 0 ∂μ

/-! ## 11. Vienna 15 (OQM E19): separability from the spectrum -/

-- Vienna 15
/-- A state that stays PPT under every global unitary is separable. The spectra on the left are
known explicitly, so this would answer the page's question, which asks for the spectra that force
separability. Proved when one side is a qubit. Open. -/
def absolutelySeparable : Prop :=
  ∀ (m n : ℕ) (ρ : Mat (Fin m × Fin n)), density ρ →
    (∀ U : Mat (Fin m × Fin n), Uᴴ * U = 1 → PPT (U * ρ * Uᴴ)) → Locc.Separable ρ

/-! ## 12. Vienna 13 (OQM N3): mutually unbiased bases -/

/-- `k` orthonormal bases of `ℂᵈ`, the columns of `B i`, with all overlaps between different bases
of size `1/√d`. -/
def unbiasedBases (d k : ℕ) : Prop :=
  ∃ B : Fin k → Mat (Fin d), (∀ i, (B i)ᴴ * B i = 1) ∧
    ∀ i j, i ≠ j → ∀ a b, ‖((B i)ᴴ * B j) a b‖^2 = (d : ℝ)⁻¹

-- Vienna 13
/-- Supply the largest number in each dimension. It is `d + 1` at prime powers. Open. -/
def unbiasedBasesNumber (answer : ℕ → ℕ) : Prop :=
  ∀ d, 2 ≤ d → IsGreatest {k | unbiasedBases d k} (answer d)

/-- The page's first case: seven bases in dimension six. Three are known. The expected answer is no,
and OQM lists dimension six as claimed. -/
def sevenBasesInDimensionSix : Prop := unbiasedBases 6 7

/-- The expected pattern: a full set exists only in prime-power dimensions. -/
def fullSetsOnlyAtPrimePowers : Prop :=
  ∀ d, 2 ≤ d → (unbiasedBases d (d + 1) ↔ IsPrimePow d)

/-! ## 13. Vienna 2 (OQM E1): undistillable implies PPT? -/

-- Vienna 2. U3 in `UnsolvedTargets` is the Werner state at the edge of the known region.
/-- Every undistillable state is PPT. A counterexample is claimed, so the expected answer is no. -/
def undistillableImpliesPPT : Prop :=
  ∀ (m n : ℕ) (ρ : Mat (Fin m × Fin n)), density ρ → ¬ BellSigns.Distillable ρ → PPT ρ

/-! ## 14. Vienna 14 (OQM A32): tough error models -/

/-- Every `e`-dimensional space of errors on `ℂⁿ` has a correcting code of dimension `c`, given by
its projector `P`. -/
def correctable (e n c : ℕ) : Prop :=
  ∀ S : Submodule ℂ (Mat (Fin n)), Module.finrank ℂ S = e →
    ∃ P : Mat (Fin n), P.IsHermitian ∧ P * P = P ∧ P.rank = c ∧
      ∀ A ∈ S, ∀ B ∈ S, ∃ z : ℂ, P * Aᴴ * B * P = z • P

-- Vienna 14
/-- Supply the largest guaranteed dimension. -/
def toughErrorModels (answer : ℕ → ℕ → ℕ) : Prop :=
  ∀ e n, 1 ≤ e → e ≤ n^2 → IsGreatest {c | correctable e n c} (answer e n)

/-- The claimed bounds, which fix the growth `n / (e² + 1)` and leave some exact values open. -/
def toughErrorBounds : Prop :=
  ∀ e n c, 1 ≤ e → e ≤ n^2 → IsGreatest {c | correctable e n c} c →
    max 1 ((n + 1) / (e^2 + 1)) ≤ c ∧ c ≤ ⌈(n : ℚ) / (e^2 + 1)⌉₊

/-! ## 15. Vienna 16 (OQM A33): preparing many copies of a state -/

def pauliString {J : Type} [Fintype J] (s : J → Fin 4) : Mat (J → Fin 2) :=
  Matrix.of fun x y => ∏ j, Universal.pauli4 (s j) (x j) (y j)

/-- The rotation `exp(iφσ)` for the Pauli string `σ`. -/
def rotation {J : Type} [Fintype J] [DecidableEq J] (g : ℝ × (J → Fin 4)) : Mat (J → Fin 2) :=
  (Real.cos g.1 : ℂ) • 1 + (Complex.I * Real.sin g.1) • pauliString g.2

/-- The least total angle that prepares `n` copies of `ψ` from blank qubits. Extra qubits may help
and must end blank. -/
def preparationCost {m : ℕ} (ψ : (Fin m → Fin 2) → ℂ) (n : ℕ) : ℝ :=
  sInf {c | ∃ (k : ℕ) (gates : List (ℝ × ((Fin n × Fin m) ⊕ Fin k → Fin 4))),
    c = (gates.map fun g => |g.1|).sum ∧
    (gates.map rotation).prod *ᵥ Pi.single 0 1 = fun x =>
      if ∀ i, x (Sum.inr i) = 0 then ∏ r, ψ fun j => x (Sum.inl (r, j)) else 0}

-- Vienna 16
/-- The cost per copy becomes polynomial in the number of qubits, although one copy can cost
exponentially much. The page asks what can be said about the cost of many copies, in this gate
set; the polynomial bound is OQM's sharp version, claimed there for CNOT counts. -/
def massProduction : Prop :=
  ∃ q : Polynomial ℕ, ∀ (m : ℕ) (ψ : (Fin m → Fin 2) → ℂ), ∑ x, ‖ψ x‖^2 = 1 →
    ∀ᶠ n : ℕ in atTop, preparationCost ψ n ≤ n * ((q.eval m : ℕ) : ℝ)

/-! ## 16. Vienna 20 (near OQM E6): reversible entanglement manipulation -/

/-- Partial transposition as a linear map. -/
def transposeB (A B : Type) : Mat (A × B) →ₗ[ℂ] Mat (A × B) where
  toFun := BellSigns.partialB
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A channel that stays a channel when both sides are partially transposed. -/
def PPTOperation {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (Λ : Mat (A × B) →ₗ[ℂ] Mat (C × D)) : Prop :=
  QuantumChannels.IsChannel Λ ∧
    QuantumChannels.IsChannel (transposeB C D ∘ₗ Λ ∘ₗ transposeB A B)

/-- PPT operations turn copies of `ρ` into `r` entangled bits per copy. -/
def pptDistills {m n : ℕ} (ρ : Mat (Fin m × Fin n)) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ Λ : Mat ((Fin k → Fin m) × (Fin k → Fin n)) →ₗ[ℂ]
        Mat (Fin (blockDim r k) × Fin (blockDim r k)),
      PPTOperation Λ ∧ close ε (Λ (copiesOf ρ k)) (maxEntangled (blockDim r k))

/-- PPT operations make copies of `ρ` from `r` entangled bits per copy. -/
def pptForms {m n : ℕ} (ρ : Mat (Fin m × Fin n)) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ Λ : Mat (Fin (blockDim r k) × Fin (blockDim r k)) →ₗ[ℂ]
        Mat ((Fin k → Fin m) × (Fin k → Fin n)),
      PPTOperation Λ ∧ close ε (Λ (maxEntangled (blockDim r k))) (copiesOf ρ k)

-- Vienna 20
/-- Under PPT operations every state yields as much entanglement as it costs. Known to be false. The
page's second question, for the smallest reversible class of operations, has no agreed statement
and is not included. -/
def pptReversible : Prop :=
  ∀ (m n : ℕ) (ρ : Mat (Fin m × Fin n)), density ρ → ∃ r : ℝ, 0 ≤ r ∧
    (∀ s, 0 ≤ s → s < r → pptDistills ρ s) ∧ ∀ s, r < s → pptForms ρ s

/-! ## 17. Vienna 23 (OQM N1): SIC measurements -/

def SIC {ι : Type} {d : ℕ} (φ : ι → Fin d → ℂ) : Prop :=
  (∀ i, star (φ i) ⬝ᵥ φ i = 1) ∧
    ∀ i j, i ≠ j → ‖star (φ i) ⬝ᵥ φ j‖^2 = ((d : ℝ) + 1)⁻¹

-- Vienna 23, problem 1
/-- `d²` equiangular lines in every dimension. For `d²` lines the common overlap must be
`1/(d+1)`. Claimed. -/
def sicEverywhere : Prop := ∀ d : ℕ, 1 ≤ d → ∃ φ : Fin d × Fin d → Fin d → ℂ, SIC φ

/-- Problem 2: the lines are one vector moved by the shift and clock operators. Problem 3, Zauner's
conjecture, also asks for an eigenvector of one fixed operator and is not included. -/
def sicCovariant : Prop :=
  ∀ (d : ℕ) [NeZero d], ∃ v : ZMod d → ℂ, ∑ k, ‖v k‖^2 = 1 ∧
    ∀ p q : ZMod d, (p, q) ≠ 0 →
      ‖∑ k, star (v k) * ZMod.stdAddChar (p * k) * v (k - q)‖^2 = ((d : ℝ) + 1)⁻¹

/-! ## 18. Vienna 24 (OQM E16): key from every entangled state -/

/-- A perfect key of size `k` shared by Alice and Bob, with shields `s` and `t` that hold what an
eavesdropper lacks. -/
def privateState {k s t : ℕ} (γ : Mat ((Fin k × Fin s) × (Fin k × Fin t))) : Prop :=
  ∃ (σ : Mat (Fin s × Fin t)) (U : Fin k → Mat (Fin s × Fin t)), density σ ∧
    (∀ i, (U i)ᴴ * U i = 1) ∧
    ∀ x y, γ x y = if x.1.1 = x.2.1 ∧ y.1.1 = y.2.1 then
      (k : ℂ)⁻¹ * (U x.1.1 * σ * (U y.1.1)ᴴ) (x.1.2, x.2.2) (y.1.2, y.2.2) else 0

/-- Local operations and public talk turn copies of `ρ` into `r` secret bits per copy. By the
theorem of Horodecki and others, distilling key against an eavesdropper who holds a purification
is the same as distilling private states. -/
def keyDistills {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Mat (A × B)) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ (s t : ℕ)
    (σ γ : Mat ((Fin (blockDim r n) × Fin s) × (Fin (blockDim r n) × Fin t))),
    Locc.LabReachable (Locc.LabState.mk (Fin n → A) (Fin n → B) (copiesOf ρ n))
      (Locc.LabState.mk _ _ σ) ∧ privateState γ ∧ close ε σ γ

-- Vienna 24
/-- Every entangled state gives key at a positive rate. Counterexamples are claimed. -/
def keyFromAllEntangled : Prop :=
  ∀ (m n : ℕ) (ρ : Mat (Fin m × Fin n)), density ρ → ¬ Locc.Separable ρ →
    ∃ r : ℝ, 0 < r ∧ keyDistills ρ r

/-! ## 19. Vienna 25 (OQM E20): lockable measures -/

/-- Local operations and classical talk turn copies of `ρ` into `r` entangled bits per copy. -/
def distills {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Mat (A × B)) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ σ : Mat (Fin (blockDim r n) × Fin (blockDim r n)),
      Locc.LabReachable (Locc.LabState.mk (Fin n → A) (Fin n → B) (copiesOf ρ n))
        (Locc.LabState.mk _ _ σ) ∧ close ε σ (maxEntangled (blockDim r n))

/-- The best rate. The set is bounded, by the local dimensions. -/
def bestRate (P : ℝ → Prop) : ℝ := sSup {r | 0 ≤ r ∧ P r}

-- Vienna 25
/-- Losing one of Alice's qubits can lower the distillable entanglement by any amount. Claimed. -/
def entanglementLockable : Prop :=
  ∀ c : ℝ, ∃ (m n : ℕ) (ρ : Mat ((Fin m × Fin 2) × Fin n)), density ρ ∧
    c ≤ bestRate (distills ρ) - bestRate (distills (Locc.traceOutAlice ρ))

/-- The same for the secret key rate. Claimed. -/
def keyLockable : Prop :=
  ∀ c : ℝ, ∃ (m n : ℕ) (ρ : Mat ((Fin m × Fin 2) × Fin n)), density ρ ∧
    c ≤ bestRate (keyDistills ρ) - bestRate (keyDistills (Locc.traceOutAlice ρ))

/-! ## 20. Vienna 27 (OQM N14): the power of the CGLMP inequalities -/

/-- The CGLMP expression for definite answers `x₀ x₁` of Alice and `y₀ y₁` of Bob, with remainders
between `0` and `d-1`. Locally it is at least `d-1`. -/
def cglmpValue (d : ℕ) (x₀ x₁ y₀ y₁ : ℤ) : ℤ :=
  (x₀ - y₀) % d + (y₀ - x₁) % d + (x₁ - y₁) % d + (y₁ - x₀ - 1) % d

-- Vienna 27, part A
/-- With two settings each, every proper facet is a CGLMP inequality after relabelling and merging
outcomes. Known to be false from four outcomes on. -/
def allFacetsCGLMP : Prop :=
  ∀ (d : ℕ) (f : Inequality 2 2 d), proper f →
    ∃ (k : ℕ) (π : Equiv.Perm (Fin 2)) (σ : Fin 2 → Equiv.Perm (Fin 2))
      (φ : Fin 2 → Fin 2 → Fin d → Fin k), 2 ≤ k ∧ (∀ i x, Function.Surjective (φ i x)) ∧
      ∀ s : Plan 2 2 d, s ∈ saturating f ↔
        let t := fun i x => ((φ i x (s (π i) (σ i x)) : Fin k) : ℤ)
        cglmpValue k (t 0 0) (t 0 1) (t 1 0) (t 1 1) = k - 1

/-- The average CGLMP value for two measurements per side on the maximally entangled state. -/
def cglmpAverage {d : ℕ} (X Y : Fin 2 → Fin d → Mat (Fin d)) : ℝ :=
  let p := fun x y a b => (maxEntangled d * (X x a ⊗ₖ Y y b)).trace.re
  ∑ a : Fin d, ∑ b : Fin d,
    (p 0 0 a b * (((a : ℤ) - b) % d : ℤ) + p 1 0 a b * (((b : ℤ) - a) % d : ℤ) +
      p 1 1 a b * (((a : ℤ) - b) % d : ℤ) + p 0 1 a b * (((b : ℤ) - a - 1) % d : ℤ))

-- Vienna 27, part B
/-- No measurements on the maximally entangled state do better than the known ones, built from
Fourier transforms and phases; the left side is their value. Claimed. The page also asks whether
these measurements are the only best ones and whether they are best against noise and in relative
entropy, which is not included. -/
def cglmpOptimal : Prop :=
  ∀ (d : ℕ) (X Y : Fin 2 → Fin d → Mat (Fin d)), 2 ≤ d → (∀ x, povm (X x)) → (∀ y, povm (Y y)) →
    4 * ∑ c : Fin d, (c : ℝ) / (2 * d^2 * Real.sin (Real.pi * (c + 1/4) / d) ^ 2) ≤
      cglmpAverage X Y

/-! ## 21. Vienna 29 (OQM E21): entanglement of formation of Gaussian states -/

abbrev Positions (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

/-- Wave functions of `m` modes of Alice and `n` modes of Bob. -/
abbrev Wave (m n : ℕ) := Lp ℂ 2 (volume : Measure (Positions m n))

def dot {m n : ℕ} (a b : Positions m n) : ℝ := a.1 ⬝ᵥ b.1 + a.2 ⬝ᵥ b.2

/-- The mean of the displacement operator, which acts by
`ψ(z) ↦ exp(i(b·z + a·b/2)) ψ(z + a)`. -/
def displacementMean {m n : ℕ} (ψ : Wave m n) (a b : Positions m n) : ℂ :=
  ∫ z, star (ψ z) * Complex.exp (Complex.I * (dot b z + dot a b / 2 : ℝ)) * ψ (z + a)

/-- A covariance matrix, with the positions first. The vacuum is the identity. -/
abbrev Covariance (m n : ℕ) :=
  Matrix ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ℝ

def spread {m n : ℕ} (V : Covariance m n) (a b : Positions m n) : ℝ :=
  let ξ := Sum.elim (Sum.elim a.1 a.2) (Sum.elim b.1 b.2)
  ξ ⬝ᵥ (V *ᵥ ξ)

def gaussianWave {m n : ℕ} (ψ : Wave m n) : Prop :=
  ∃ (V : Covariance m n) (u v : Positions m n), ∀ a b, displacementMean ψ a b =
    Complex.exp (Complex.I * (dot u a + dot v b : ℝ) - (spread V a b / 4 : ℝ))

/-- The entanglement of a pure state: the least Shannon entropy of a complete measurement on
Alice's side, which is the entropy of her reduced state. -/
def waveEntanglement {m n : ℕ} (ψ : Wave m n) : ENNReal :=
  ⨅ e : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure (Fin m → ℝ))),
    ∑' k, ENNReal.ofReal (Real.negMulLog (∫ y, ‖∫ x, star (e k x) * ψ (x, y)‖^2))

/-- A probability measure on pure states that averages to the centred Gaussian state with
covariance matrix `V`. -/
def mixesTo {m n : ℕ} (V : Covariance m n) (μ : @Measure (Wave m n) (borel _)) : Prop :=
  μ univ = 1 ∧ (∀ᵐ ψ ∂μ, ‖ψ‖ = 1) ∧
    ∀ a b, ∫ ψ, displacementMean ψ a b ∂μ = Complex.exp (-(spread V a b / 4 : ℝ))

def formation {m n : ℕ} (V : Covariance m n) (allowed : Set (Wave m n)) : ENNReal :=
  ⨅ μ ∈ {μ : @Measure (Wave m n) (borel _) | mixesTo V μ ∧ ∀ᵐ ψ ∂μ, ψ ∈ allowed},
    ∫⁻ ψ, waveEntanglement ψ ∂μ

-- Vienna 29
/-- Mixtures of Gaussian pure states reach the entanglement of formation. For them it is known that
one squeezed state with Gaussian displacements is enough, which is the page's wording. Matrices
that belong to no state give infinity on both sides. Claimed. -/
def gaussianFormation : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → ∀ V : Covariance m n,
    formation V univ = formation V {ψ | gaussianWave ψ}

/-! ## 22. Vienna 31: measuring copies one at a time -/

/-- The best chance of a right guess when `N` copies are measured one after another and each
measurement may depend on the earlier results. `w j` is the chance of state `j` together with the
results so far. -/
def oneByOne {n d : ℕ} (ψ : Fin d → Fin n → ℂ) : ℕ → (Fin d → ℝ) → ℝ
  | 0, w => ⨆ j, w j
  | N + 1, w => sSup {v | ∃ (k : ℕ) (E : Fin k → Mat (Fin n)), povm E ∧
      v = ∑ i, oneByOne ψ N fun j => w j * (star (ψ j) ⬝ᵥ (E i *ᵥ ψ j)).re}

/-- The best chance of a right guess with one measurement on all `N` copies. -/
def together {n d : ℕ} (ψ : Fin d → Fin n → ℂ) (N : ℕ) (w : Fin d → ℝ) : ℝ :=
  let Ψ := fun (j : Fin d) (x : Fin N → Fin n) => ∏ i, ψ j (x i)
  sSup {v | ∃ E : Fin d → Mat (Fin N → Fin n), povm E ∧
    v = ∑ j, w j * (star (Ψ j) ⬝ᵥ (E j *ᵥ Ψ j)).re}

-- Vienna 31
/-- For equally likely states that a unitary permutes in a cycle, measuring copy by copy reaches the
error exponent of the best joint measurement. The page asks to reach the minimum error
"asymptotically"; equality of exponents is the reading used here, and in that reading the question
is settled. -/
def individualMeasurements : Prop :=
  ∀ (n d : ℕ) (ψ : Fin d → Fin n → ℂ) (U : Mat (Fin n)), 0 < d → Uᴴ * U = 1 →
    (∀ j, star (ψ j) ⬝ᵥ ψ j = 1) → (∀ j, ψ (finRotate d j) = U *ᵥ ψ j) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      1 - oneByOne ψ N (fun _ => (d : ℝ)⁻¹) ≤
        Real.exp (δ * N) * (1 - together ψ N fun _ => (d : ℝ)⁻¹)

/-! ## 23. Vienna 34 (OQM N13): is the quantum set semialgebraic? -/

-- Vienna 34
/-- In every scenario finitely many polynomial inequalities describe the closure of the quantum set.
A closed semialgebraic set is a finite union of sets given by weak inequalities. Counterexamples are
claimed, already for two parties. -/
def quantumSetSemialgebraic : Prop :=
  ∀ N M K : ℕ,
    ∃ pieces : List (List (MvPolynomial ((Fin N → Fin K) × (Fin N → Fin M)) ℝ)),
      ∀ T : Table N M K, T ∈ closure {T | quantum T} ↔
        ∃ fs ∈ pieces, ∀ f ∈ fs, 0 ≤ MvPolynomial.eval (fun i => T i.1 i.2) f

/-! ## 24. Vienna 36: composition of decoherence functionals -/

-- Vienna 36
/-- A decoherence functional that is not positive, although all its tensor powers are weakly
positive. Histories list the values of `m` properties, each of which can be measured, so sums over
different values of one property do not interfere. Without that last condition any matrix with
nonnegative entries would do. The answer is no. Lemma 12 of Dowker and Wilkes (arXiv:2011.06120)
covers functionals with an entry that is not nonnegative. The page's reference 5, by Boes and
Navascués, covers the others, which decoherence makes diagonal. -/
def composableNonpositive : Prop :=
  ∃ (m k : ℕ) (D : Mat (Fin m → Fin k)), D.IsHermitian ∧ ∑ s, ∑ t, D s t = 1 ∧
    (∀ x a b, a ≠ b → ∑ s with s x = a, ∑ t with t x = b, D s t = 0) ∧
    (∀ n : ℕ, 0 < n → ∀ S : Finset (Fin n → Fin m → Fin k),
      0 ≤ (∑ s ∈ S, ∑ t ∈ S, ∏ i, D (s i) (t i)).re) ∧
    ¬ D.PosSemidef

/-! ## 25. Vienna 38 (OQM C12): the PPT-squared conjecture -/

-- Vienna 38
/-- Swapping with two PPT states leaves a separable state, whatever the measurement result `R` on
the middle systems. A counterexample is claimed. -/
def pptSquared : Prop :=
  ∀ (a b c d : ℕ) (ρ : Mat (Fin a × Fin b)) (σ : Mat (Fin c × Fin d)) (R : Mat (Fin b × Fin c)),
    density ρ → density σ → PPT ρ → PPT σ → R.PosSemidef →
    Locc.Separable (Matrix.of fun (i j : Fin a × Fin d) => ∑ x, ∑ x', ∑ y, ∑ y',
      ρ (i.1, x) (j.1, x') * σ (y, i.2) (y', j.2) * R (x', y') (x, y))

/-! ## 26. Vienna 40 (OQM M14): the refined Bessis–Moussa–Villani conjecture -/

/-- The mean trace of all words with `n` letters `A` and `m` letters `B`. -/
def wordMean {d : ℕ} (n m : ℕ) (A B : Mat (Fin d)) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n,
    ((List.ofFn fun i => if i ∈ S then A else B).prod).trace.re) / ((n + m).choose n : ℝ)

/-- The lower half. Claimed. -/
def wordMeanLower : Prop :=
  ∀ (d n m : ℕ) (α β : Mat (Fin d)), α.IsHermitian → β.IsHermitian →
    (NormedSpace.exp ((n : ℂ) • α + (m : ℂ) • β)).trace.re ≤
      wordMean n m (NormedSpace.exp α) (NormedSpace.exp β)

/-- The upper half. Known to be false. -/
def wordMeanUpper : Prop :=
  ∀ (d n m : ℕ) (A B : Mat (Fin d)), A.PosSemidef → B.PosSemidef →
    wordMean n m A B ≤ (A ^ n * B ^ m).trace.re

-- Vienna 40
/-- The conjecture as listed. Its upper half fails, so only `wordMeanLower` is left. -/
def refinedBMV : Prop := wordMeanLower ∧ wordMeanUpper

/-! ## 27. Vienna 42 (OQM F12): reversible dynamics beyond quantum theory -/

def tensor {a b : ℕ} (α : Fin a → ℝ) (β : Fin b → ℝ) : Fin a × Fin b → ℝ :=
  fun i => α i.1 * β i.2

/-- A compact convex set of states that spans its space, with `u` the certain event. -/
def stateSpace {ι : Type} [Fintype ι] (Ω : Set (ι → ℝ)) (u : ι → ℝ) : Prop :=
  IsCompact Ω ∧ Convex ℝ Ω ∧ (∀ ω ∈ Ω, u ⬝ᵥ ω = 1) ∧ Submodule.span ℝ Ω = ⊤

/-- States `Ω`, allowed effects `E` and reversible transformations `G`, transitive on pure
states. -/
def transitiveSystem {a : ℕ} (Ω E : Set (Fin a → ℝ)) (u : Fin a → ℝ)
    (G : Set (Matrix (Fin a) (Fin a) ℝ)) : Prop :=
  stateSpace Ω u ∧ u ∈ E ∧ Submodule.span ℝ E = ⊤ ∧
  (∀ e ∈ E, ∀ ω ∈ Ω, 0 ≤ e ⬝ᵥ ω ∧ e ⬝ᵥ ω ≤ 1) ∧ (∀ g ∈ G, (g *ᵥ ·) '' Ω = Ω) ∧
  ∀ α ∈ extremePoints ℝ Ω, ∀ β ∈ extremePoints ℝ Ω, ∃ g ∈ G, g *ᵥ α = β

/-- A linear map into quantum states on a tensor product that keeps all local probabilities. -/
def embedsInQuantum {a b : ℕ} (Ω : Set (Fin a × Fin b → ℝ)) (E : Set (Fin a → ℝ))
    (F : Set (Fin b → ℝ)) (u : Fin a → ℝ) (v : Fin b → ℝ) : Prop :=
  ∃ (k l : ℕ) (J : (Fin a × Fin b → ℝ) →ₗ[ℝ] Mat (Fin k × Fin l))
    (P : (Fin a → ℝ) → Mat (Fin k)) (Q : (Fin b → ℝ) → Mat (Fin l)),
    P u = 1 ∧ Q v = 1 ∧ (∀ ω ∈ Ω, density (J ω)) ∧ (∀ e ∈ E, effect (P e)) ∧
    (∀ f ∈ F, effect (Q f)) ∧ ∀ e ∈ E, ∀ f ∈ F, ∀ ω ∈ Ω,
      ((P e ⊗ₖ Q f) * J ω).trace = ((tensor e f ⬝ᵥ ω : ℝ) : ℂ)

-- Vienna 42
/-- If a locally tomographic composite of two transitive systems has a reversible transformation
that creates correlations, it embeds in quantum theory. The page says "not of the form
`T_A ⊗ T_B`"; asking for correlations also excludes a mere swap. The product state may be mixed, so
a classical CNOT counts. OQM reports checked counterexamples built from a square system and a
classical bit, and claimed ones whose local systems do not split into sectors. -/
def reversibleDynamicsEmbeds : Prop :=
  ∀ (a b : ℕ) (Ω₁ E : Set (Fin a → ℝ)) (Ω₂ F : Set (Fin b → ℝ)) (u : Fin a → ℝ) (v : Fin b → ℝ)
    (G : Set (Matrix (Fin a) (Fin a) ℝ)) (G' : Set (Matrix (Fin b) (Fin b) ℝ))
    (Ω : Set (Fin a × Fin b → ℝ)) (T : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ),
    transitiveSystem Ω₁ E u G → transitiveSystem Ω₂ F v G' → stateSpace Ω (tensor u v) →
    (∀ α ∈ Ω₁, ∀ β ∈ Ω₂, tensor α β ∈ Ω) →
    (∀ e ∈ E, ∀ f ∈ F, ∀ ω ∈ Ω, 0 ≤ tensor e f ⬝ᵥ ω ∧ tensor e f ⬝ᵥ ω ≤ 1) →
    (∀ g ∈ G, ∀ h ∈ G', ((g ⊗ₖ h) *ᵥ ·) '' Ω = Ω) → (T *ᵥ ·) '' Ω = Ω →
    (∃ α ∈ Ω₁, ∃ β ∈ Ω₂, ∀ α' β', T *ᵥ tensor α β ≠ tensor α' β') →
    embedsInQuantum Ω E F u v

/-! ## 28. Vienna 43 (inside OQM F9): purifying extensibly causal processes

An operation of Alice takes the input `Fin a` to the output `Fin a'` and is given by its Choi matrix
on `Fin a × Fin a'`. Bob's ports are `b` and `b'`. -/

def choiChannel {I O : Type} [Fintype O] [DecidableEq I] (R : Mat (I × O)) : Prop :=
  R.PosSemidef ∧ ∀ i j, ∑ o, R (i, o) (j, o) = if i = j then 1 else 0

def instrument {I O : Type} [Fintype O] [DecidableEq I] {k : ℕ} (R : Fin k → Mat (I × O)) : Prop :=
  (∀ s, (R s).PosSemidef) ∧ choiChannel (∑ s, R s)

/-- Chances add up to one for all local operations, with no assumed order between the parties. -/
def process {a a' b b' : ℕ} (W : Mat ((Fin a × Fin a') × (Fin b × Fin b'))) : Prop :=
  W.PosSemidef ∧ ∀ R S, choiChannel R → choiChannel S → (W * (R ⊗ₖ S)).trace = 1

def distribution {X Y A B : ℕ} (p : Fin X → Fin Y → Fin A → Fin B → ℝ) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧ ∀ x y, ∑ a, ∑ b, p x y a b = 1

/-- A mixture of a table without signals from Bob to Alice and one without signals from Alice to
Bob. -/
def causalTable {X Y A B : ℕ} (p : Fin X → Fin Y → Fin A → Fin B → ℝ) : Prop :=
  ∃ (t : ℝ) (q r : Fin X → Fin Y → Fin A → Fin B → ℝ), 0 ≤ t ∧ t ≤ 1 ∧ distribution q ∧
    distribution r ∧ (∀ x y y' a, ∑ b, q x y a b = ∑ b, q x y' a b) ∧
    (∀ x x' y b, ∑ a, r x y a b = ∑ a, r x' y a b) ∧
    ∀ x y a b, p x y a b = t * q x y a b + (1 - t) * r x y a b

/-- The process together with a shared state `ρ` as an extra input for both parties. -/
def withInput {a a' b b' c d : ℕ} (W : Mat ((Fin a × Fin a') × (Fin b × Fin b')))
    (ρ : Mat (Fin c × Fin d)) : Mat (((Fin a × Fin c) × Fin a') × ((Fin b × Fin d) × Fin b')) :=
  Matrix.of fun i j => W ((i.1.1.1, i.1.2), (i.2.1.1, i.2.2)) ((j.1.1.1, j.1.2), (j.2.1.1, j.2.2)) *
    ρ (i.1.1.2, i.2.1.2) (j.1.1.2, j.2.1.2)

/-- No causal inequality is violated, also when the parties share any extra state. -/
def extensiblyCausal {a a' b b' : ℕ} (W : Mat ((Fin a × Fin a') × (Fin b × Fin b'))) : Prop :=
  ∀ (c d : ℕ) (ρ : Mat (Fin c × Fin d)), density ρ → ∀ (X Y A B : ℕ)
    (R : Fin X → Fin A → Mat ((Fin a × Fin c) × Fin a'))
    (S : Fin Y → Fin B → Mat ((Fin b × Fin d) × Fin b')),
    (∀ x, instrument (R x)) → (∀ y, instrument (S y)) →
    causalTable fun x y s t => (withInput W ρ * (R x s ⊗ₖ S y t)).trace.re

/-- The map from past to future when Alice applies `V` and Bob applies `V'` inside `U`. -/
def loop {a a' b b' p f : ℕ}
    (U : Matrix (Fin f × Fin a × Fin b) (Fin p × Fin a' × Fin b') ℂ)
    (V : Matrix (Fin a') (Fin a) ℂ) (V' : Matrix (Fin b') (Fin b) ℂ) : Matrix (Fin f) (Fin p) ℂ :=
  Matrix.of fun e q => ∑ i, ∑ j, ∑ o, ∑ r, U (e, i, j) (q, o, r) * V o i * V' r j

/-- `W` comes from a unitary with a global past and future. The past starts in its first state and
the future is discarded. Every choice of local channels inside `U` must again give a channel. -/
def purifiable {a a' b b' : ℕ} (W : Mat ((Fin a × Fin a') × (Fin b × Fin b'))) : Prop :=
  ∃ (p f : ℕ) (U : Matrix (Fin f × Fin a × Fin b) (Fin (p + 1) × Fin a' × Fin b') ℂ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (∀ (k l : ℕ) (V : Fin k → Matrix (Fin a') (Fin a) ℂ) (V' : Fin l → Matrix (Fin b') (Fin b) ℂ),
      ∑ i, (V i)ᴴ * V i = 1 → ∑ i, (V' i)ᴴ * V' i = 1 →
      ∑ i, ∑ j, (loop U (V i) (V' j))ᴴ * loop U (V i) (V' j) = 1) ∧
    ∀ x y, W x y = ∑ e, U (e, x.1.1, x.2.1) (0, x.1.2, x.2.2) *
      star (U (e, y.1.1, y.2.1) (0, y.1.2, y.2.2))

-- Vienna 43
/-- Two parties without a further past or future; the page allows any number. A counterexample is
claimed in this setting, which would also settle the general question. -/
def extensiblyCausalPurifiable : Prop :=
  ∀ (a a' b b' : ℕ) (W : Mat ((Fin a × Fin a') × (Fin b × Fin b'))),
    process W → extensiblyCausal W → purifiable W

/-! ## 29. Vienna 47 (OQM E18): bound information -/

/-- A public discussion about `n` symbols each, with private coins. The parties take turns, every
message is public, and at the end each names a key of size `L`. -/
structure Discussion (x y n L : ℕ) where
  (coinsA coinsB size rounds : ℕ)
  coins_pos : 0 < coinsA ∧ 0 < coinsB
  sayA : (Fin n → Fin x) → Fin coinsA → List (Fin size) → Fin size
  sayB : (Fin n → Fin y) → Fin coinsB → List (Fin size) → Fin size
  keyA : (Fin n → Fin x) → Fin coinsA → List (Fin size) → Fin L
  keyB : (Fin n → Fin y) → Fin coinsB → List (Fin size) → Fin L

/-- The public record after some rounds, newest message first. -/
def Discussion.record {x y n L : ℕ} (D : Discussion x y n L) (s : Fin n → Fin x)
    (t : Fin n → Fin y) (i : Fin D.coinsA) (j : Fin D.coinsB) : ℕ → List (Fin D.size)
  | 0 => []
  | k + 1 =>
    let h := D.record s t i j k
    (if Even k then D.sayA s i h else D.sayB t j h) :: h

/-- The mean of `g` over the source and the coins, where `g` sees both keys, the public record and
Eve's symbols. -/
def Discussion.mean {x y z n L : ℕ} (D : Discussion x y n L)
    (P : Fin x → Fin y → Fin z → ℝ)
    (g : Fin L → Fin L → List (Fin D.size) → (Fin n → Fin z) → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ e, ∑ i, ∑ j, (∏ r, P (s r) (t r) (e r)) / (D.coinsA * D.coinsB) *
    let h := D.record s t i j D.rounds
    g (D.keyA s i h) (D.keyB t j h) h e

/-- `r` secret bits per symbol: the keys agree, and no test tells Alice's key from a uniform one
that is independent of the record and of Eve's symbols. -/
def secretRate {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ D : Discussion x y n (blockDim r n),
    D.mean P (fun k k' _ _ => if k = k' then 0 else 1) ≤ ε ∧
    ∀ g : Fin (blockDim r n) → List (Fin D.size) → (Fin n → Fin z) → Bool,
      |D.mean P (fun k _ h e => if g k h e then 1 else 0) -
        D.mean P (fun _ _ h e => (∑ k, if g k h e then 1 else 0) / (blockDim r n : ℝ))| ≤ ε

/-- Eve can process her symbol so that `X` and `Y` become independent given the result. -/
def explainedByEve {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) : Prop :=
  ∃ (k : ℕ) (C : Fin z → Fin k → ℝ), (∀ e w, 0 ≤ C e w) ∧ (∀ e, ∑ w, C e w = 1) ∧
    let Q := fun s t w => ∑ e, P s t e * C e w
    ∀ s t w, Q s t w * ∑ s', ∑ t', Q s' t' w = (∑ t', Q s t' w) * ∑ s', Q s' t w

-- Vienna 47
/-- A distribution that costs secret bits to make but yields none. The cost is zero exactly when
`explainedByEve` holds, because the intrinsic information bounds it from below and is attained
for finite alphabets. Yes, by Pauwels, Gisin and Renner; Lean proof in oqm-e18. -/
def boundInformation : Prop :=
  ∃ (x y z : ℕ) (P : Fin x → Fin y → Fin z → ℝ), (∀ s t e, 0 ≤ P s t e) ∧
    ∑ s, ∑ t, ∑ e, P s t e = 1 ∧ (∀ r : ℝ, 0 < r → ¬ secretRate P r) ∧ ¬ explainedByEve P

end ViennaTargets
