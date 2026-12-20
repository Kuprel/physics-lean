import math.Charges
import math.EvaporationStatement
import math.NoisyBell
import math.VacuumDictionary
import math.Measurement
import math.ManyBitPauli
import math.RegisterEntropy

/-!
# Mathematical problem statements

The open questions ask for constructions, bounds or equivalences in specified
mathematical models. Their parameters need no calibration against observed
data. The registry links the open problems in `todo.txt` to their predicates.
Earlier benchmarks share notation with physical problems.
-/

open Theory Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace UnsolvedTargets

/-! ## Finite systems and information -/

-- Solved. On an acyclic network an integral flow routes the independent bits.
def jointRecords {n : ℕ} (o : Fin n) (bits : Fin n → ℕ) (cap : Fin n → Fin n → ℕ) : Prop :=
  (∃ f : Fin n → Fin n → ℕ, (∀ i j, f i j ≤ cap i j) ∧ (∀ j, f o j = 0) ∧
    ∀ i, i ≠ o → (∑ j, f i j) = bits i + ∑ j, f j i) ↔
  ∀ s : Finset (Fin n), o ∉ s →
    (∑ i ∈ s, bits i) ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, cap i j

-- Include the first cut points. Paths start in the interior. A parameter in [0,1) covers the full future path.
def sheetCoverage {Event : Type} (paths : Set (ℝ → Event)) (sheet : Set Event) : Prop :=
  ∀ γ ∈ paths, ∃ t ∈ Ico (0 : ℝ) 1, γ t ∈ sheet

abbrev Mat (ι : Type) := Matrix ι ι ℂ
def density {ι : Type} [Fintype ι] (ρ : Mat ι) := ρ.PosSemidef ∧ ρ.trace = 1

-- x,y index settings, a,b index outcomes. The weights cannot depend on x or y.
def localTable {X Y A B : ℕ} (p : Fin X → Fin Y → Fin A → Fin B → ℝ) : Prop :=
  ∃ n : ℕ, ∃ w : Fin n → ℝ, ∃ f : Fin n → Fin X → Fin A, ∃ g : Fin n → Fin Y → Fin B,
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ x y a b, p x y a b = ∑ i, if f i x = a ∧ g i y = b then w i else 0

-- Solved. localForProjectors is locality for all finite families of local projectors.
-- Supply exact algorithms lo and hi and the order-three real Grothendieck constant K.
def visibility (localForProjectors : NoisyBell.Pair → Prop) (K : ℝ) (lo hi : ℕ → ℚ) : Prop :=
  let v := sSup {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ localForProjectors (NoisyBell.state x)}
  v = 1 / K ∧ ∀ n, (lo n : ℝ) ≤ v ∧ v ≤ (hi n : ℝ) ∧ hi n - lo n ≤ (1/2 : ℚ)^n

-- The algebraic inequality also makes sense on unrealizable profiles.
def zhangYeung (S : Finset (Fin 4) → ℝ) : Prop :=
  let I := fun (a b : Fin 4) => S {a} + S {b} - S {a,b}
  let J := fun (a b c : Fin 4) => S {a,c} + S {b,c} - S {c} - S {a,b,c}
  I 0 1 ≤ 2 * J 0 1 2 + J 0 2 1 + J 1 2 0 + J 0 1 3 + I 2 3

/-- The same density matrix must supply all fifteen nonempty marginals.
The entropy scale is one. Pure states are covered by ZhangYeung.pure. -/
-- U2 quantum-zhang-yeung
def quantumZhangYeung : Prop :=
  ∀ (D : Fin 4 → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    [∀ i, DecidableEq (D i)] (ρ : Mat (RegisterEntropy.Config D)),
    density ρ → zhangYeung (RegisterEntropy.profile 1 ρ)

-- U9. Build the copy state by regrouping the tensor factors by laboratory.
abbrev Copies (m n k : ℕ) := (Fin k → Fin m) × (Fin k → Fin n)
def copies {m n : ℕ} (ρ : Mat (Fin m × Fin n)) (k : ℕ) : Mat (Copies m n k) :=
  Matrix.of fun i j => ∏ r, ρ (i.1 r, i.2 r) (j.1 r, j.2 r)

def povm {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ} (E : Fin a → Mat ι) : Prop :=
  (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1

open scoped Kronecker in
-- U9 many-copy-nonlocality
def manyCopyNonlocality : Prop :=
  ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ¬Locc.Separable ρ →
    ∃ k X Y A B : ℕ, 0 < k ∧ 0 < X ∧ 0 < Y ∧
      ∃ E : Fin X → Fin A → Mat (Fin k → Fin m),
      ∃ F : Fin Y → Fin B → Mat (Fin k → Fin n),
        (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
        ¬localTable (fun x y a b => ((copies ρ k * (E x a ⊗ₖ F y b)).trace).re)

-- U3. The d times projector has entry one exactly on pairs of diagonal indices.
def wernerTest (d : ℕ) : Mat (Fin d × Fin d) :=
  1 - Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then (1/2 : ℂ) else 0

-- U3 werner-distillation
def wernerEndpoint : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 ≤ n →
  ∀ x : Copies d d n → ℂ, (∑ i, ‖x i‖^2) = 1 →
    (∃ u v u' v' : (Fin n → Fin d) → ℂ, ∀ i j, x (i,j) = u i * v j + u' i * v' j) →
    0 ≤ (∑ i, ∑ j, star (x i) * copies (wernerTest d) n i j * x j).re

-- U8. Qubit l of a register is coordinate l. Pauli words use the labels of
-- ManyBitPauli.pauliString, where 0, 1, 2, 3 stand for I, X, Y, Z.
namespace Depolarizing
open ManyBitPauli
open scoped Matrix

/-- One use applies I, X, Y, Z with probabilities 1 - q, q/3, q/3, q/3. -/
def weight (q : ℝ) : Fin 4 → ℝ := ![1 - q, q / 3, q / 3, q / 3]

/-- The Kraus operator of n independent uses for the Pauli word P. -/
def noise (q : ℝ) {n : ℕ} (P : Labels n) : Register n :=
  (Real.sqrt (∏ l, weight q (P l)) : ℂ) • pauliString P

/-- A trace-preserving Kraus family of any finite length. -/
def tracePreserving {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] {a : ℕ}
    (K : Fin a → Matrix β α ℂ) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

/-- Entanglement fidelities of codes that send k qubits through n uses. The
encoder E and the decoder D are channels, and nothing else is shared. The coded
channel has Kraus operators D j * noise q P * E i on d = 2^k levels. F is
Schumacher's ∑ |tr A|² / d², the overlap ⟨Φ|(id ⊗ Λ)(Φ)|Φ⟩ for the maximally
entangled state Φ. -/
def fidelity (q : ℝ) (n k : ℕ) : Set ℝ :=
  {F | ∃ (a b : ℕ) (E : Fin a → Matrix (Bits n) (Bits k) ℂ)
      (D : Fin b → Matrix (Bits k) (Bits n) ℂ), tracePreserving E ∧ tracePreserving D ∧
      F = (∑ i, ∑ j, ∑ P : Labels n, ‖(D j * noise q P * E i).trace‖ ^ 2) / (2 ^ k) ^ 2}

/-- Positive capacity. For some r > 0 and all large n, a code sends at least
r n qubits through n uses, and the fidelities tend to one. -/
def good (q : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ k : ℕ → ℕ, ∃ f : ℕ → ℝ,
    (∀ᶠ n in atTop, r * n ≤ k n ∧ f n ∈ fidelity q n (k n)) ∧ Tendsto f atTop (𝓝 1)

end Depolarizing

-- U8 depolarizing-capacity
def depolarizing : Prop :=
  sSup {q : ℝ | q ∈ Icc (0 : ℝ) (3/4) ∧ Depolarizing.good q} = 1/4

-- Solved. P is a projective decomposition of the identity, K a channel's Kraus family.
open scoped Matrix in
def stableRecords {d m n : ℕ} (P : Fin m → Mat (Fin d)) (K : Fin n → Mat (Fin d)) : Prop :=
  let step := fun ρ : Mat (Fin d) => ∑ j, K j * ρ * (K j)ᴴ
  (∀ i ρ, density ρ → P i * ρ = ρ → ∀ t : ℕ, P i * (step^[t] ρ) = step^[t] ρ) ↔
    ∀ i j, (1 - P i) * K j * P i = 0

-- The unconditioned record cannot be concentrated on one outcome.
def noSingleSlot {d m : ℕ} (ρ : Mat (Fin d)) (K : Fin m → Mat (Fin d)) : Prop :=
  let w := fun i => (Measurement.branch K ρ i).trace.re
  (∃ i j, i ≠ j ∧ 0 < w i ∧ 0 < w j) → ¬∃ i, ∀ j, j ≠ i → w j = 0

-- U4. Coordinates enumerate the nonempty unions with a common cutoff.
-- U4 hrt-inequalities
def areaInequalities {n : ℕ} (rt hrt : Set (Fin (2^n - 1) → ℝ)) : Prop :=
  ∀ c : Fin (2^n - 1) → ℝ, (∀ a ∈ rt, 0 ≤ ∑ i, c i * a i) →
    ∀ a ∈ hrt, 0 ≤ ∑ i, c i * a i

def cpQuartet {n : ℕ} (V : Mat (Fin n)) : Prop :=
  ∃ i k j l, (V i j * V k l * star (V i l * V k j)).im ≠ 0

-- Solved. See checks/CheckStrongCP.lean for nonsingular three-family matrices,
-- their mixing matrix V, φ = arg det(Mu Md) and a periodic potential.
def strongCP (V : Mat (Fin 3)) (φ : ℝ) (potential : ℝ → ℝ → ℝ) : Prop :=
  cpQuartet V ∧ ∀ θ, (∃ a, IsMinOn (potential θ) univ a) ∧
    ∀ a, IsMinOn (potential θ) univ a →
      ∃ k : ℤ, θ + φ + a = 2 * Real.pi * k

-- Solved. A nonzero Majorana term acquires twice the field's phase.
def neutrinoCharges : Prop :=
  (∀ u e, Charges.Consistent (Charges.familyWithNeutrino u e) →
    (∀ t : ℝ, Complex.exp ((2 * Charges.neutrino e * t : ℝ) * Complex.I) = 1) →
    Charges.neutrino e = 0 ∧ u = 2/3 ∧ e = -1) ∧
  ∃ u e, Charges.Consistent (Charges.familyWithNeutrino u e) ∧ Charges.neutrino e ≠ 0

-- Solved. Use the mixing matrices arising from the allowed nondegenerate Yukawa pairs.
def families (mixing : (n : ℕ) → Set (Mat (Fin n))) : Prop :=
  ∀ n : ℕ, 0 < n →
    let castList := (List.replicate n (Charges.family (2/3) (-1))).flatten
    (Charges.Consistent castList ∧ ∃ V ∈ mixing n, cpQuartet V) ↔ 3 ≤ n

-- Solved. Earlier outcome probabilities take both instrument settings as arguments.
def noInfluence {X Y A : Type} (p : X → Y → A → ℝ) :=
  ∀ x y y' a, p x y a = p x y' a

def orderTest {X Y A B : Type} (plusCoherent plusMixed : ℝ)
    (ab spaceA : X → Y → A → ℝ) (ba spaceB : Y → X → B → ℝ) : Prop :=
  plusCoherent ≠ plusMixed ∧ noInfluence ab ∧ noInfluence ba ∧
    noInfluence spaceA ∧ noInfluence spaceB

/-! ## Fields and statistical mechanics -/

-- U18. Use the November Wilson construction for each compact matrix
-- gauge group with simple Lie algebra. A match supplies the short-distance
-- expansions for this run. Use one strictly increasing choice of periods
-- for the hierarchy and the Hamiltonian. The spectrum must have a vacuum,
-- a positive energy and an open interval separating the two.
-- math/yang-mills/CheckMatched.lean fixes the four parameters to the
-- public definitions and proves the equivalent bundled formulation.
-- U18 yang-mills-gap
def yangMillsGap {G : Type} (simple : G → Prop) (Run : G → Type*)
    (Match : ∀ g, Run g → Type*)
    (energies : ∀ g, Run g → (periods : ℕ → ℕ) → StrictMono periods → Set ℝ) : Prop :=
  ∀ g, simple g → ∃ run : Run g, Nonempty (Match g run) ∧
    ∃ periods : ℕ → ℕ, ∃ inc : StrictMono periods,
      let S := energies g run periods inc
      0 ∈ S ∧ S ⊆ Ici 0 ∧ (∃ e ∈ S, 0 < e) ∧ ∃ Δ : ℝ, 0 < Δ ∧ Disjoint S (Ioo 0 Δ)

-- U20. Colour acts on finite-energy asymptotic particles of the continuum theory.
-- Supply exact algorithms lo and hi for the mass ratio.
-- U20 qcd-confinement
def qcd {Group Particle : Type} (act : Group → Particle → Particle)
    (pion nucleon : ℝ → ℂ) (lo hi : ℕ → ℚ) : Prop :=
  let mass := fun (C : ℝ → ℂ) (m : ℝ) =>
    (∀ᶠ t in atTop, C t ≠ 0) ∧ Tendsto (fun t => -Real.log ‖C t‖ / t) atTop (𝓝 m)
  (∀ g x, act g x = x) ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ mass pion a ∧ mass nucleon b ∧
    ∀ n, (lo n : ℝ) ≤ b / a ∧ b / a ≤ (hi n : ℝ) ∧ hi n - lo n ≤ (1/2 : ℚ)^n

-- U17. L indexes regularized theories, T reflection-positive continuum theories.
-- Test indexes all gauge-invariant smeared observables at the chosen charged mass.
-- A proof of ¬qed for the specified data answers the question in the negative.
-- U17 qed-uv-completion
def qed {L T Test : Type} (a volume force : L → ℝ) (r : ℝ)
    (lattice : L → Test → ℂ) (continuum : T → Test → ℂ) : Prop :=
  ∃ seq : ℕ → L, ∃ t : T, ∃ g : ℝ, 0 < g ∧
    Tendsto (a ∘ seq) atTop (𝓝 0) ∧ Tendsto (volume ∘ seq) atTop atTop ∧
    (∀ i, Tendsto (fun n => lattice (seq n) i) atTop (𝓝 (continuum t i))) ∧
    Tendsto (fun n => 4 * Real.pi * r^2 * |force (seq n)|) atTop (𝓝 g)

-- U7. Use the one-electron Pauli-Fierz dynamics at the fixed nucleus, with
-- smooth UV form factor χ. The allowed packets are smooth transverse photons.
-- create h t is creation with the freely propagated packet h at time t, on its
-- natural domain. below g is the spectral subspace strictly below ionization.
-- A list of length zero includes the dressed ground space. No photon-number
-- bound is assumed. The limits in H are strong limits.
-- U7 atomic-radiative-decay
def atomicScattering {H Packet : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : ℝ → ℝ → H ≃ₗᵢ[ℂ] H) (groundEnergy ionization : ℝ → ℝ)
    (below : ℝ → Submodule ℂ H) (create : Packet → ℝ → H → H) : Prop :=
  let eigen := fun (g E : ℝ) (v : H) => ∀ t : ℝ,
    U g t v = Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) • v
  let outgoing := fun (g : ℝ) (hs : List Packet) (v : H) (t : ℝ) =>
    U g (-t) (hs.foldr (fun h ψ => create h t ψ) (U g t v))
  ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → χ 0 ≠ 0 →
  ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Ioo (0 : ℝ) ε, groundEnergy g < ionization g →
    (∃ v : H, v ≠ 0 ∧ eigen g (groundEnergy g) v) →
    (∀ E < ionization g, ∀ v : H, v ≠ 0 → eigen g E v → E = groundEnergy g) →
    (∀ hs v, eigen g (groundEnergy g) v → ∃ w, Tendsto (outgoing g hs v) atTop (𝓝 w)) ∧
    (Submodule.span ℂ {w | w ∈ below g ∧ ∃ hs v, eigen g (groundEnergy g) v ∧
      Tendsto (outgoing g hs v) atTop (𝓝 w)}).topologicalClosure = below g

-- U13. `Ising` builds the critical law μ of the zero-field nearest-neighbour
-- ferromagnet on ℤ³ from finite boxes. Test the law of the entire rescaled field
-- on smooth compactly supported functions, using a single normalizer. Every
-- admissible normalizing test f₀ must work. The limit at 0 from above includes
-- every sequence of spacings. Covariance forces C 1 = 0, so the limit F is centered
-- and is Gaussian exactly when E exp(i F f) = exp(-E (F f)² / 2) for every test f.
open MeasureTheory
open scoped Distributions
abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev Test3 := 𝓓((⊤ : TopologicalSpace.Opens Space3), ℝ)
abbrev Spins := (Fin 3 → ℤ) → Bool

def spin (σ : Spins) (i : Fin 3 → ℤ) : ℝ := if σ i then 1 else -1

def magnetization (a : ℝ) (f : Test3) (σ : Spins) : ℝ :=
  a^3 * ∑' i : Fin 3 → ℤ, f (WithLp.toLp 2 (fun j => a * (i j : ℝ))) * spin σ i

-- λ is the local length scale of a conformal transformation. The distance
-- identity includes translations, rotations, dilations and sphere inversions.
def spinCovariance (Δ : ℝ) (C : (n : ℕ) → (Fin n → Space3) → ℝ) : Prop :=
  ∀ n (x y : Fin n → Space3) (scale : Fin n → ℝ), Function.Injective x →
    (∀ i, 0 < scale i) →
    (∀ i j, dist (y i) (y j)^2 = scale i * scale j * dist (x i) (x j)^2) →
    C n x = (∏ i, (scale i) ^ Δ) * C n y

-- Zero field and coupling J = 1 on the boxes {-L,…,L}³, with free boundary condition.
namespace Ising

def box (L : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L

/-- s lists the minus spins. All other spins are plus. -/
def config (s : Finset (Fin 3 → ℤ)) : Spins := fun x => decide (x ∉ s)

/-- Each nearest-neighbour pair inside the box is counted once. -/
def bonds (L : ℕ) (σ : Spins) : ℝ :=
  ∑ x ∈ box L, ∑ j : Fin 3,
    if x + Pi.single j 1 ∈ box L then spin σ x * spin σ (x + Pi.single j 1) else 0

/-- The expectation of g in the box for the Gibbs weight exp(β bonds). -/
def mean (β : ℝ) (L : ℕ) (g : Spins → ℝ) : ℝ :=
  (∑ s ∈ (box L).powerset, Real.exp (β * bonds L (config s)) * g (config s)) /
    ∑ s ∈ (box L).powerset, Real.exp (β * bonds L (config s))

/-- The sum over the box of the correlations of σ₀ and σₓ. -/
def susceptibility (β : ℝ) (L : ℕ) : ℝ :=
  ∑ x ∈ box L, mean β L fun σ => spin σ 0 * spin σ x

/-- The set contains 0, where every susceptibility is 1. Classically it is [0, β_c): it is
bounded (Peierls), susceptibilities grow with β (Griffiths) and are unbounded at β_c (Simon,
Lieb). Aizenman, Barsky and Fernández showed that magnetization starts at the same β_c. -/
def criticalBeta : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ BddAbove (range (susceptibility β))}

/-- The moments of μ are the limits of the box correlations at β_c. Once the box contains A,
the correlations increase with L (Griffiths), so the limits exist and are the moments of a law.
Moments of ±1 spins determine the law, so μ is unique. The transition is continuous (Aizenman,
Duminil-Copin, Sidoravicius 2015), so μ is the unique Gibbs law (Lebowitz, Martin-Löf). -/
def freeLimit (μ : Measure Spins) : Prop :=
  ∀ A : Finset (Fin 3 → ℤ),
    Tendsto (fun L => mean criticalBeta L fun σ => ∏ x ∈ A, spin σ x) atTop
      (𝓝 (∫ σ, ∏ x ∈ A, spin σ x ∂μ))

end Ising

-- U13 critical-3d-ising-limit
def criticalIsing : Prop :=
  ∃ μ : Measure Spins, IsProbabilityMeasure μ ∧ Ising.freeLimit μ ∧ ∀ f₀ : Test3,
  let Z := fun a => Real.sqrt (∫ σ, magnetization a f₀ σ ^ 2 ∂μ)
  let Φ := fun a f σ => magnetization a f σ / Z a
  let point := fun (a : ℝ) (x : Space3) (σ : Spins) =>
    spin σ (fun j => ⌊x j / a⌋) / Z a
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  (∀ x, 0 ≤ f₀ x) → (∃ x, 0 < f₀ x) →
  (∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < Z a) ∧
  ∃ F : ℝ → (Test3 →L[ℝ] ℝ), ∃ Δ : ℝ, ∃ C : (n : ℕ) → (Fin n → Space3) → ℝ,
    0 < Δ ∧ spinCovariance Δ C ∧
    (∀ f, Measurable (fun t => F t f) ∧
      Tendsto (fun a => ∫ σ, Complex.exp (Complex.I * (Φ a f σ : ℂ)) ∂μ)
        (𝓝[>] 0) (𝓝 (∫ t, Complex.exp (Complex.I * (F t f : ℂ)) ∂ν))) ∧
    (∫ t, F t f₀ ^ 2 ∂ν) = 1 ∧
    (∃ f, ∫ t, Complex.exp (Complex.I * (F t f : ℂ)) ∂ν ≠
      (Real.exp (-(∫ t, F t f ^ 2 ∂ν) / 2) : ℂ)) ∧
    (∀ n (x : Fin n → Space3), Function.Injective x →
      Tendsto (fun a => ∫ σ, ∏ i, point a (x i) σ ∂μ) (𝓝[>] 0) (𝓝 (C n x))) ∧
    (∀ n (f : Fin n → Test3), Pairwise (fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) →
      Integrable (fun t => ∏ i, F t (f i)) ν ∧
      (∫ t, ∏ i, F t (f i) ∂ν) = ∫ x : Fin n → Space3, C n x * ∏ i, f i (x i)) ∧
    ∃ x : Fin 4 → Space3, Function.Injective x ∧
      let pair := fun i j => C 2 ![x i, x j]
      C 4 x ≠ pair 0 1 * pair 2 3 + pair 0 2 * pair 1 3 + pair 0 3 * pair 1 2

/-! ## Quantum codes and many-body systems -/

open scoped Matrix Fin.CommRing

-- U1. The Bravyi-Kitaev threshold has the same Bloch coordinate 1/√7
-- on each axis. The output trace is the probability of postselection.
namespace Magic
open ManyBitPauli

/-- A Clifford unitary sends every Hermitian Pauli word to a signed Pauli word. -/
def clifford {n : ℕ} (U : Register n) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
  ∀ s : Labels n, ∃ r : Labels n,
    U * pauliString s * Uᴴ = pauliString r ∨ U * pauliString s * Uᴴ = -pauliString r

/-- Keep bit 0 and project all remaining bits onto the all-zero word.
The trace is the probability of this outcome. -/
def accepted {m : ℕ} (U : Register (m+1)) : BitMat :=
  let embed : Fin 2 → Bits (m+1) := fun b i => if i = 0 then b else 0
  let t := 1 / Real.sqrt 7
  let state := piKron (fun _ : Fin (m+1) => Qubit.ρ t t t)
  (U * state * Uᴴ).submatrix embed embed

end Magic

/- A40 (https://openquantumproblems.com/p/A40). For the T-axis state with
error ε, the expectation of X + Y + Z is √3 (1 - 2ε). At ε₅ = (7 - √21)/14
it is 3/√7. Twirling by cyclic permutations of the axes preserves it.

Why a strict gain suffices even for a fixed iterated protocol. With small
fixed probability λ, test two extra independent pairs for the singlet by
Bell measurements and run the winning branch only if both tests pass.
Otherwise (probability 1 - λ) run the five-qubit protocol. Reject failed
tests or failed branches and twirl each accepted qubit. Each singlet test
passes with probability ε(1 - ε). Thus at ε₅ the new branch contributes a
strict gain, and near zero it can contribute at most O(ε²) loss. The
five-qubit branch succeeds with positive probability at zero and its output
error is O(ε²). On the remaining compact subinterval of (0, ε₅) its gain
has a positive minimum, so sufficiently small λ preserves strict improvement.
Continuity extends improvement past ε₅. The only possible limit of the
decreasing error sequence there or below is zero.

Conversely, at ε₅ some finite stage of any convergent protocol improves
one output's T fidelity. This beats every stabilizer state (axis sum ≤ 1).
Campbell and Browne, arXiv:0908.0838, Theorem 1, give a stabilizer code
reduction at least as good. Its Clifford decoder sends the accepted code
space to one logical qubit and zero syndrome bits, as below. -/
-- U1 magic-state-threshold
def magicStateThreshold : Prop :=
  ∃ m : ℕ, ∃ U : ManyBitPauli.Register (m+1), Magic.clifford U ∧
    let σ := Magic.accepted U
    let A := Qubit.σx + Qubit.σy + Qubit.σz
    0 < σ.trace.re ∧ 3 * σ.trace.re < Real.sqrt 7 * (A * σ).trace.re

-- U5. Work over the binary field. For independent phase errors at 27/250
-- the integer weights have common denominator 250^(2L²).
namespace Toric

abbrev Site (L : ℕ) := Fin L × Fin L
abbrev Chain (L : ℕ) := Site L × Bool → Fin 2
abbrev Checks (L : ℕ) := Site L → Fin 2
abbrev Decoder (L : ℕ) := Checks L → Chain L

variable {L : ℕ} [NeZero L]

/-- false labels the edge going right, true the edge going up. -/
def syndrome (e : Chain L) : Checks L := fun v =>
  e (v,false) + e ((v.1-1,v.2),false) + e (v,true) + e ((v.1,v.2-1),true)

/-- A face is indexed by its lower left vertex. -/
def boundary (f : Checks L) : Chain L := fun ⟨v,d⟩ =>
  f v + if d then f (v.1-1,v.2) else f (v.1,v.2-1)

def weight (e : Chain L) : ℕ :=
  ∏ i, if e i = 0 then 223 else 27

/-- The decoder sees only the syndrome. A residual winding around the torus
is a failure even if every check passes. -/
def failureWeight (D : Decoder L) : ℕ := by
  classical
  exact ∑ e : Chain L, if ∃ f : Checks L, e + D (syndrome e) = boundary f then 0 else weight e

end Toric

/-- At p = 27/250, for each k > 0 the optimal failure probability is eventually
less than 1/k. Write L = n+3 so all tori are nondegenerate. -/
-- U5 toric-code-threshold
def toricCodeThreshold : Prop :=
  ∀ k : ℕ, 0 < k → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ D : Toric.Decoder (n+3), k * Toric.failureWeight D < 250 ^ (2 * (n+3)^2)

/-- Orthogonal projector onto the eigenvectors of A at a, or zero if absent. -/
def eigenProjector {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Mat ι) (a : ℂ) : Mat ι :=
  let E := LinearMap.ker (Matrix.toEuclideanLin (A - a • (1 : Mat ι)))
  Matrix.toEuclideanLin.symm E.starProjection.toLinearMap

-- U11. Each electron in the active Landau level has orbital spin S = flux/2.
-- Construct the Hamiltonian on all words and test only alternating vectors.
namespace MooreRead

def flux (n : ℕ) := 2*n - 3
abbrev Orb (n : ℕ) := Fin (flux n + 1)
abbrev Word (n : ℕ) := Fin n → Orb n

/-- The orbital labelled i has z-component i - flux/2. -/
def z (n : ℕ) : Mat (Orb n) :=
  Matrix.diagonal (fun i => (i.val : ℂ) - (flux n : ℂ) / 2)

def raiseSpin (n : ℕ) : Mat (Orb n) :=
  Matrix.of fun i j => if i.val = j.val + 1 then
    (Real.sqrt (((flux n - j.val) * (j.val + 1) : ℕ) : ℝ) : ℂ) else 0

/-- Apply A to slot i and leave the other slots alone. -/
def atSite {n : ℕ} (i : Fin n) (A : Mat (Orb n)) : Mat (Word n) :=
  Matrix.of fun x y => ∏ b : Fin n,
    if b = i then A (x b) (y b) else if x b = y b then 1 else 0

/-- J² = Jz² + Jz + J₋J₊. Select spin j = 3 flux/2 - 3. -/
def triplet {n : ℕ} (T : Finset (Fin n)) : Mat (Word n) :=
  let Z := ∑ i ∈ T, atSite i (z n)
  let R := ∑ i ∈ T, atSite i (raiseSpin n)
  let j : ℂ := 3 * (flux n : ℂ) / 2 - 3
  eigenProjector (Z * Z + Z + Rᴴ * R) (j * (j+1))

def hamiltonian (n : ℕ) : Mat (Word n) :=
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, triplet T

def alternating {n : ℕ} (ψ : Word n → ℂ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ x : Word n, ψ (x ∘ Equiv.swap i j) = -ψ x

end MooreRead

-- U11 moore-read-gap
def mooreReadGap : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ n : ℕ, 4 ≤ n → Even n →
    ∀ E : ℝ, 0 < E → ∀ ψ : MooreRead.Word n → ℂ,
      ψ ≠ 0 → MooreRead.alternating ψ →
      MooreRead.hamiltonian n *ᵥ ψ = (E : ℂ) • ψ → Δ ≤ E

-- U12. Index the tori by L = 8(n+1), so 7L²/8 = 56(n+1)². Include all spin
-- sectors of that particle number. The two spin labels are 0 and 1.
namespace Hubbard

abbrev side (n : ℕ) := 8 * (n+1)
abbrev Site (n : ℕ) := Fin (side n) × Fin (side n)
abbrev Mode (n : ℕ) := Site n × Fin 2
abbrev Config (n : ℕ) := Finset (Mode n)
abbrev Sector (n : ℕ) := {s : Config n // s.card = 56 * (n+1)^2}

variable {n : ℕ}

def number (a : Mode n) : ℕ :=
  2 * (a.1.1.val * side n + a.1.2.val) + a.2.val

/-- Annihilation in the ordered occupation basis. -/
def c (a : Mode n) : Mat (Config n) :=
  Matrix.of fun s t => if a ∈ t ∧ s = t.erase a then
    (-1 : ℂ) ^ (t.filter (fun b => number b < number a)).card else 0

def right (x : Site n) : Site n := (x.1 + 1, x.2)
def up (x : Site n) : Site n := (x.1, x.2 + 1)

def hop (x y : Site n) : Mat (Config n) :=
  ∑ σ : Fin 2, (c (x,σ))ᴴ * c (y,σ)

def occupations (a : Mode n) : Mat (Config n) := (c a)ᴴ * c a

def restrictSector (A : Mat (Config n)) : Mat (Sector n) :=
  A.submatrix (fun s => s.val) (fun s => s.val)

def hamiltonian (n : ℕ) : Mat (Sector n) :=
  let T := ∑ x : Site n, (hop x (right x) + hop x (up x))
  let V := ∑ x : Site n, occupations (x,0) * occupations (x,1)
  restrictSector (-(T + Tᴴ) + (8 : ℂ) • V)

def singlet (x y : Site n) : Mat (Config n) :=
  c (x,0) * c (y,1) - c (x,1) * c (y,0)

/-- First compose the lowering and raising operators on full Fock space,
then restrict the product to the fixed particle number. -/
def pairObservable (n : ℕ) : Mat (Sector n) :=
  let D := ∑ x : Site n, (singlet x (right x) - singlet x (up x))
  restrictSector (Dᴴ * D)

end Hubbard

/-- The normalized ground projector avoids choosing a state inside a degenerate
ground space. Positive trace and H - E I ≥ 0 certify that E is the lowest energy.
A proof of ¬hubbardDWaveOrder answers the question in the negative. -/
-- U12 hubbard-d-wave-order
def hubbardDWaveOrder : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ E : ℝ,
      let H := Hubbard.hamiltonian n
      let P := eigenProjector H (E : ℂ)
      (H - (E : ℂ) • 1).PosSemidef ∧ 0 < P.trace.re ∧
      δ * (Hubbard.side n : ℝ)^4 * P.trace.re ≤ (P * Hubbard.pairObservable n).trace.re

/-! ## Proton decay and supersymmetric models -/

-- U19. The input table comes from Wilson gauge theory with u,d,s overlap
-- quarks, θ = 0 and no electromagnetism. One light mass is shared by u,d.
namespace ProtonDecay

structure Bare where
  gaugeCoupling : ℝ
  light : ℝ
  strange : ℝ
  positive : 0 < gaugeCoupling ∧ 0 < light ∧ 0 < strange

/-- Zero-momentum two-point functions and spin-resolved plateau ratios at
one volume and source separation. Use the same renormalized insertion
ε_{abc}(u_aᵀ C P_R d_b) P_L u_c for both ratios. Divide out the external
state overlaps and the rest spinor normalization. Quote the vacuum and
pion ratios in units of m_p³ and m_p² respectively. The pion momentum is
along −z, rounded to the closest allowed momentum in the box. -/
structure Correlators where
  pion : ℂ
  kaon : ℂ
  proton : ℂ
  vacuumRatio : Mat (Fin 2)
  pionRatio : ℝ → Mat (Fin 2)

/-- First increase the box at fixed separation, then increase the separation. -/
def plateau (C : ℕ → ℕ → Mat (Fin 2)) (B : Mat (Fin 2)) : Prop :=
  ∃ f : ℕ → Mat (Fin 2), (∀ t, Tendsto (fun L => C L t) atTop (𝓝 (f t))) ∧
    Tendsto f atTop (𝓝 B)

def mass (C : ℕ → ℕ → ℂ) (m : ℝ) : Prop :=
  0 < m ∧ ∃ f : ℕ → ℂ, (∀ t, Tendsto (fun L => C L t) atTop (𝓝 (f t))) ∧
    (∀ᶠ t in atTop, f t ≠ 0) ∧
    Tendsto (fun t : ℕ => -Real.log ‖f t‖ / t) atTop (𝓝 m)

/-- The masses are in lattice units. In the proton rest frame q² = 0
requires a pion momentum of magnitude (m_p² − m_π²)/(2m_p). -/
structure Measurement where
  pion : ℝ
  kaon : ℝ
  proton : ℝ
  vacuum : Mat (Fin 2)
  transition : Mat (Fin 2)

def extract (D : ℕ → ℕ → Correlators) (s : Measurement) : Prop :=
  let k := (s.proton^2 - s.pion^2) / (2 * s.proton)
  mass (fun L t => (D L t).pion) s.pion ∧
  mass (fun L t => (D L t).kaon) s.kaon ∧
  mass (fun L t => (D L t).proton) s.proton ∧ s.pion < s.proton ∧
  plateau (fun L t => (D L t).vacuumRatio) s.vacuum ∧
  plateau (fun L t => (D L t).pionRatio k) s.transition

end ProtonDecay

/-- The two left-handed spin components at rest give A I and
W₀ I + (q⁰/m_p) W₁ (I − σz) in proton units. In particular, the spin-up
matrix element isolates W₀, as CheckTargetSanity.spin_up_ratio shows.
Taking the lattice proton mass to zero sets the continuum limit at fixed
physical proton mass. -/
-- U19 proton-decay-form-factor
def protonDecayFormFactor (data : ProtonDecay.Bare → ℕ → ℕ → ProtonDecay.Correlators) : Prop :=
  ∃ bare : ℕ → ProtonDecay.Bare, ∃ s : ℕ → ProtonDecay.Measurement,
    (∀ n, ProtonDecay.extract (data (bare n)) (s n)) ∧
    Tendsto (fun n => (s n).proton) atTop (𝓝 0) ∧
    Tendsto (fun n => (s n).pion / (s n).proton) atTop (𝓝 (135 / 938)) ∧
    Tendsto (fun n => (s n).kaon / (s n).proton) atTop (𝓝 (495 / 938)) ∧
    ∃ A W₀ W₁ : ℂ, A ≠ 0 ∧
      let k : ℂ := (1 - (135 / 938 : ℂ)^2) / 2
      Tendsto (fun n => (s n).vacuum) atTop (𝓝 (A • (1 : Mat (Fin 2)))) ∧
      Tendsto (fun n => (s n).transition) atTop
        (𝓝 (W₀ • (1 : Mat (Fin 2)) + (k * W₁) • (1 - Qubit.σz))) ∧
      0 < ‖W₀‖ / ‖A‖

/-- A limit of measured values. The defining condition includes the existence
of the relevant integrals or traces and is required throughout a tail of the
filter, so no value is needed at a singular endpoint. -/
def observableLimit {α β : Type} [TopologicalSpace β]
    (l : Filter α) (value : α → β → Prop) (y : β) : Prop :=
  ∃ f : α → β, (∀ᶠ x in l, value x (f x)) ∧ Tendsto f l (𝓝 y)

-- U15. Ten traceless Hermitian matrices with the Euclidean chiral Pfaffian.
namespace IKKT
open ManyBitPauli

/-- Nine real symmetric, pairwise anticommuting Clifford generators on
four bits. Labels 0,1,2,3 stand for I,X,Y,Z respectively. -/
def spatial (i : Fin 9) : Register 4 :=
  let words : Fin 9 → Labels 4 :=
    ![![1,0,0,0], ![3,0,0,0], ![2,2,0,0], ![2,1,0,2], ![2,1,2,1],
      ![2,1,2,3], ![2,3,1,2], ![2,3,2,0], ![2,3,3,2]]
  pauliString (words i)

def gamma (i : Fin 10) : Register 4 :=
  if h : i.val < 9 then spatial ⟨i.val, h⟩ else Complex.I • (1 : Register 4)

abbrev Colour (n : ℕ) [NeZero n] := {p : Fin n × Fin n // p ≠ (0, 0)}
abbrev Config (n : ℕ) [NeZero n] := Fin 10 → Colour n → ℝ
abbrev Fermion (n : ℕ) [NeZero n] := Colour n × Bits 4

variable {n : ℕ} [NeZero n]

/-- Real coordinates in the traceless Hermitian space. The constant
Jacobian of this basis cancels from each normalized observable. -/
def generator (a : Colour n) : Mat (Fin n) :=
  let i := a.val.1
  let j := a.val.2
  if i = j then Matrix.single i i 1 - Matrix.single 0 0 1
  else if i < j then Matrix.single i j 1 + Matrix.single j i 1
  else Matrix.single i j Complex.I - Matrix.single j i Complex.I

def field (A : Config n) (i : Fin 10) : Mat (Fin n) :=
  ∑ a : Colour n, (A i a : ℂ) • generator a

def comm (X Y : Mat (Fin n)) : Mat (Fin n) := X * Y - Y * X

def action (ε : ℝ) (A : Config n) : ℂ :=
  let X := field A
  (-(n : ℂ) / 4) * (∑ i, ∑ j, ((comm (X i) (X j))^2).trace) +
    ((n : ℂ) * ε / 2) * ∑ i : Fin 10, ((i.val : ℂ) + 1) * ((X i)^2).trace

def fermionMatrix (A : Config n) : Mat (Fermion n) :=
  Matrix.of fun a b => ∑ i : Fin 10, gamma i a.2 b.2 *
    (generator a.1 * comm (field A i) (generator b.1)).trace

/-- Pair the two values of the first bit at each colour and remaining
three-bit word. The signed permutation sum counts each pairing 2^m m!
times. Keep the complex phase in both numerator and denominator. -/
def pfaffian (M : Mat (Fermion n)) : ℂ := by
  classical
  let m := 8 * Fintype.card (Colour n)
  let pair : Colour n → Bits 3 → Fin 2 → Fermion n :=
    fun a x t => (a, Fin.cons t x)
  exact (∑ σ : Equiv.Perm (Fermion n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ a : Colour n, ∏ x : Bits 3, M (σ (pair a x 0)) (σ (pair a x 1))) /
    ((2 : ℂ)^m * (m.factorial : ℂ))

def weight (ε : ℝ) (A : Config n) : ℂ :=
  pfaffian (fermionMatrix A) * Complex.exp (-action ε A)

/-- The nonzero partition function cancels when dividing by the sum of
the ten expected extents. Ratios of integrals precede both limits. -/
def profile (n : ℕ) [NeZero n] (ε : ℝ) (r : Fin 10 → ℂ) : Prop :=
  let w : Config n → ℂ := weight ε
  let moment (i : Fin 10) (A : Config n) := ((field A i)^2).trace * w A
  let v (i : Fin 10) := ∫ A, moment i A
  Integrable w ∧ (∫ A, w A) ≠ 0 ∧ (∀ i, Integrable (moment i)) ∧
    (∑ i, v i) ≠ 0 ∧ ∀ i, r i = v i / ∑ j, v j

end IKKT

-- U15 ikkt-three-extended-directions
def ikktDirections : Prop :=
  ∃ R : Fin 10 → ℝ, (∀ i, 0 < R i) ∧ R 0 = R 1 ∧ R 1 = R 2 ∧
    (∀ i : Fin 10, 3 ≤ i.val → R i < R 2) ∧
    observableLimit (𝓝[>] (0 : ℝ))
      (fun ε => observableLimit atTop (fun n : ℕ => IKKT.profile (n+2) ε))
      (fun i => (R i : ℂ))

-- U16. For each N and μ > 0, levels N μ must enumerate the full U(N)
-- gauge-singlet spectrum of the supersymmetric BMN Hamiltonian, repeated
-- with multiplicity, in the normalization λ = 1 of arXiv:2210.04881,
-- (3.1)-(3.4). Deriving this spectrum from the model is part of the target.
namespace BFSS

/-- Both thermal traces must converge. A quotient of default values for
divergent sums would not define the internal energy. -/
def thermalEnergy (level : ℕ → ℝ) (T E : ℝ) : Prop :=
  let w (k : ℕ) := Real.exp (-level k / T)
  ∃ Z U : ℝ, HasSum w Z ∧ 0 < Z ∧ HasSum (fun k => level k * w k) U ∧ E = U / Z

def coefficient : ℝ :=
  (9 / 14) * ((4 : ℝ)^13 * 15^2 * (Real.pi / 7)^14) ^ (1 / 5 : ℝ)

end BFSS

/-- The order is large N at fixed mass and temperature, then removal
of the BMN mass, then low temperature. -/
-- U16 bfss-thermal-energy
def bfssThermalEnergy (levels : ℕ → ℝ → ℕ → ℝ) : Prop :=
  observableLimit (𝓝[>] (0 : ℝ)) (fun T =>
    observableLimit (𝓝[>] (0 : ℝ)) (fun μ =>
      observableLimit atTop (fun (N : ℕ) (r : ℝ) =>
        0 < N ∧ ∃ E : ℝ, BFSS.thermalEnergy (levels N μ) T E ∧
          r = E / ((N : ℝ)^2 * T ^ (14 / 5 : ℝ))))) BFSS.coefficient

/-! ## Cosmology, gravity and scattering -/

-- Solved. EntropyArrow.md constructs an expanding test gas and a fixed
-- partition. μ is the initial law and volume is the volume of the cell
-- reached by the dynamics. See TestGas.arrow and checks/CheckSolvedTargets.lean.
def entropyArrow {Ω : Type} (μ : ℕ → Set Ω → ℝ) (volume : ℕ → ℝ → Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧
    Tendsto (fun n => μ n {x | c * n ≤ Real.log (volume n (t n) x) -
      Real.log (volume n 0 x)}) atTop (𝓝 1)

-- Solved. TensorWaves.planck_scale_graviton_dispersion constructs the free
-- spin-two Hamiltonian and proves this bound for all regulators.
-- See checks/CheckSolvedTargets.lean and GravitonDispersion.md.
def dispersion {Reg : Type} (ω : Reg → ℝ → ℝ) (G h : ℝ) : Prop :=
  ∃ α C q₀ : ℝ, 0 ≤ C ∧ 0 < q₀ ∧ q₀ < 1 ∧ ∀ r p, 0 < p →
    let q := G * h * p^2
    0 < q → q ≤ q₀ → |ω r p ^ 2 / p^2 - 1 - α * q| ≤ C * q^2

-- U10. For 3L/(2G) ≥ 1 restrict the modes to the common invariant domain.
-- This tests one proposed code. Positivity of energy, the representation
-- and optimality among all admissible codes remain separate obligations.
def virasoro {D : Type} [AddCommGroup D] [Module ℝ D] (modes : ℤ → D → D) (c : ℝ) : Prop :=
  ∀ m n : ℤ, ∀ v, modes m (modes n v) - modes n (modes m v) =
    ((m : ℝ) - n) • modes (m+n) v +
    (if m+n = 0 then (c / 12 * ((m : ℝ)^3 - m)) • v else 0)

-- U10 bulk-boundary-stress-matching
def boundaryCode {D H K : Type} [AddCommGroup D] [Module ℝ D]
    (L G : ℝ) (left right : ℤ → D → D)
    (wedge : Set (K → K)) (interval : Set (H → H)) (isometries : Set (K → H))
    (centralCharge : ℝ) : Prop :=
  centralCharge = 3 * L / (2 * G) ∧ virasoro left centralCharge ∧
  virasoro right centralCharge ∧ (∀ i j v, left i (right j v) = right j (left i v)) ∧
  ∃ V ∈ isometries, ∀ O ∈ wedge, ∃ B ∈ interval, ∀ x, B (V x) = V (O x)

-- U14. Use the 3+1 dimensional spectrum with continuous-spin radius ρ and scalar
-- mass m. Supply the physical channels and residues, the Wigner action, and
-- the common analytic sheets of each candidate before testing the amplitudes.
-- The soft prescription gives the regulated amplitude as the cutoff ε falls.
-- For S = 1 + iT, cut j k is the phase-space contraction of Tⱼ† with Tₖ.
-- split j k contracts the two lower-point amplitudes over the pole states.
structure ScatteringData (Channel Motion Pole : Type) where
  mixed : Set Channel
  act : Motion → Channel → Channel
  phase : Motion → Channel → ℂ
  reverse : Channel → Channel
  crossed : Channel → Channel
  crossingPhase : Channel → ℂ
  sheet : Channel → Set ℂ
  physicalPoint : Channel → ℂ
  crossedPoint : Channel → ℂ
  poleChannel : Pole → Channel
  polePoint : Pole → ℂ
  connected : ℕ → Channel → ℂ
  regulated : ℝ → ℕ → Channel → ℂ
  full : ℕ → Channel → ℂ
  cut : ℕ → ℕ → Channel → ℂ
  split : ℕ → ℕ → Pole → ℂ

-- U14 continuous-spin-scattering
def continuousSpinScattering {Channel Motion Pole : Type} (ρ m : ℝ)
    (models : ℝ → ℝ → Set (ScatteringData Channel Motion Pole)) : Prop :=
  0 < ρ ∧ 0 < m ∧ ∃ T ∈ models ρ m,
    (∃ n, ∃ c ∈ T.mixed, T.connected n c ≠ 0) ∧
    ∀ n : ℕ, ∃ F : Channel → ℂ → ℂ,
      (∀ c, IsOpen (T.sheet c) ∧ IsConnected (T.sheet c) ∧
        AnalyticOnNhd ℂ (F c) (T.sheet c) ∧
        T.physicalPoint c ∈ closure (T.sheet c) ∧ T.crossedPoint c ∈ closure (T.sheet c) ∧
        Tendsto (F c) (𝓝[T.sheet c] (T.physicalPoint c)) (𝓝 (T.connected n c)) ∧
        Tendsto (F c) (𝓝[T.sheet c] (T.crossedPoint c))
          (𝓝 (T.crossingPhase c * T.connected n (T.crossed c))) ∧
        Tendsto (fun ε => T.regulated ε n c) (𝓝[>] 0) (𝓝 (T.connected n c)) ∧
        (∀ g, T.connected n (T.act g c) = T.phase g c * T.connected n c) ∧
        -Complex.I * (T.full n c - star (T.full n (T.reverse c))) =
          ∑ j ∈ Finset.range (n+1), T.cut j (n-j) c) ∧
      ∀ p, let c := T.poleChannel p
           let z₀ := T.polePoint p
           z₀ ∈ closure (T.sheet c) ∧ z₀ ∉ T.sheet c ∧
           Tendsto (fun z => (z-z₀) * F c z) (𝓝[T.sheet c] z₀)
             (𝓝 (∑ j ∈ Finset.range (n+1), T.split j (n-j) p))

/-! ## Information in a de Sitter causal patch -/

-- For each model in todo.txt, derive reads W from W localized preparations
-- and a single measurement in the observer's algebra with ωᵢ(Eⱼ) = δᵢⱼ.
-- Include the preparation and detector stress in the same evolution.
-- The two-message example is a separate existence requirement.
-- U21 cosmological-horizon
def cosmologicalHorizon (reads : ℕ → Prop) (G h H : ℝ) : Prop :=
  0 < G → 0 < h → 0 < H → ∀ n, 0 < n → reads n → Real.log n ≤ Real.pi / (G * h * H^2)

/-! ## Black-hole evaporation -/

-- Finite packet benchmark retained for CheckShellEvaporation.lean.
-- The final isometry and entropy come from the sequential emission maps.
-- err n k is the supremum of trace distances over inputs and all k-packet subsets.
def evaporation (finalDim : ℕ → ℕ → ℕ) (maxEntropy : ℕ → ℕ → ℝ)
    (err : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ d, 2 ≤ d → (∀ᶠ n in atTop, finalDim d n = 1 ∧ maxEntropy d n = 0) ∧
    ∀ k, Tendsto (fun n => err d n k) atTop (𝓝 0)

-- U22. H is the full collapse sector. K includes soft modes in the original
-- asymptotic region. Derive Φ, the remnant probability and time translations
-- from the same dynamics in the regulator-free late-time limit.
-- Φ ψ χ x y = ⟨x|Φ(|ψ⟩⟨χ|)|y⟩. See CheckEvaporationEndpoint.lean for the
-- equivalent tests using external references and regulated matrix elements.
-- The low-energy limit, Hawking flux and mass loss remain required in todo.txt.
def evaporationScattering {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K)
    (remnant : H → ℝ) (Φ : H → H → K → K → ℂ) : Prop :=
  (∀ ψ, ‖ψ‖ = 1 → remnant ψ = 0) ∧
  ∃ V : H →ₗᵢ[ℂ] K, (∀ t ψ, V (U t ψ) = W t (V ψ)) ∧
    ∀ ψ χ x y, Φ ψ χ x y = inner ℂ x (V ψ) * inner ℂ (V χ) y

-- U22. Fix the microscopic Hamiltonians, collapse sector and instruments
-- before testing recovery. The incident source and the local detector
-- must pass independent calibrations. Both answers require the same
-- collapse, Hawking emission, probability and energy tests.
def evaporationFromCollapse {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] (S : EvaporationCollapse.Setup H K J) : Prop :=
  EvaporationStatement.Positive S

-- A defect in the setup alone does not constitute a counterexample.
def evaporationCounterexample {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] (S : EvaporationCollapse.Setup H K J) : Prop :=
  EvaporationStatement.Negative S

-- Exhibit a qualifying model and decide whether every qualifying model
-- recovers the entire state. A negative answer requires a qualifying countermodel.
-- U22 black-hole-evaporation-unitarity
def evaporationForced : Prop := EvaporationStatement.Forced

def evaporationCountermodel : Prop := EvaporationStatement.Countermodel

-- Existence must be established independently of either verdict.
def evaporationRealizable : Prop := EvaporationStatement.Realizable

/-! ## Exact bulk–boundary equivalence

For each finite rank and matched couplings, both theories, their vacua,
observables and source functionals must be constructed independently.
The predicate records the required equivalence once those data are given.
Choosing one model as a copy of the other does not settle the problem.
For regular cyclic models with a common converging source prescription,
`Theory.CyclicDictionary.duality_iff` reduces this predicate to equality of
ordered vacuum responses with rational time arguments. -/

-- U23 exact-ads-cft
def duality {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {Obs Src : Type}
    (Ω : H) (ω : K) (U : ℝ → H → H) (V : ℝ → K → K) (A : Obs → H → H)
    (B : Obs → K → K) (Z W : Src → ℂ) : Prop :=
  Theory.CyclicDictionary.Duality Ω ω U V A B Z W

/-! ## Finite-rank singlets and scalar return probabilities

Each question specifies a reduced model. In particular the Wick sum
below is a free-field test for a proposed extension of the two-point
dictionary. The interacting theories in U23 have additional requirements.
-/

namespace SingletProbe

/-- The first two legs belong to insertion 0 and the last two to insertion 1. -/
def slot : Fin 4 → Fin 2 := ![0,0,1,1]

abbrev Propagator := Fin 2 → Fin 2 → ℂ

/-- Every bijection of the four incoming legs with the four outgoing
legs contributes its propagators provided the colours agree. -/
def wick (D : ℕ) (G : Propagator) : ℂ :=
  (∑ σ : Equiv.Perm (Fin 4), ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    ∏ i : Fin 4, if ![a,b] (slot i) = ![c,e] (slot (σ i))
      then G (slot i) (slot (σ i)) else 0) / (2*(D:ℂ))^2

def free (G : Propagator) := (G 0 0 * G 1 1)^2 + (G 0 1 * G 1 0)^2

def cross (G : Propagator) := G 0 0 * G 1 1 * G 0 1 * G 1 0

end SingletProbe

/-- Solved U24 singlet-four-point. See `Theory.SingletFour.solution` in `SingletFourPoint.lean`.

What correction to a free bulk scalar is forced by the first nontrivial
four-point test? Take D = N²−1 independent free complex components with
N ≥ 2. At two incoming and two outgoing sites insert the quadratic singlet
∑ₐ φₐ²/√(2D) and its conjugate. Let Gᵢⱼ be the constituent propagator
from incoming i to outgoing j. Sum all 24 Wick bijections with matching
colours. Prove that after subtracting (G₀₀G₁₁)² + (G₀₁G₁₀)² the answer
is (4/D)G₀₀G₁₁G₀₁G₁₀. Characterize exactly when the correction vanishes. -/
def singletFourPoint : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ G : SingletProbe.Propagator,
    let D := N^2-1
    SingletProbe.wick D G - SingletProbe.free G = 4/(D:ℂ)*SingletProbe.cross G ∧
    (SingletProbe.wick D G = SingletProbe.free G ↔ SingletProbe.cross G = 0)

namespace ScalarProbe
open scoped InnerProductSpace Quaternion

/-- x is the squared sine of half the time or angular separation.
u is the squared spatial radius on the future unit hyperboloid. -/
def signal (d : ℕ) (u x : ℝ) := ((1+u*x)^(2*d))⁻¹

def fitted (d : ℕ) (B : ℝ) := (B⁻¹) ^ (1/(2*(d:ℝ))) - 1
def curve (d : ℕ) (B x : ℝ) := signal d (fitted d B) x
def separation (d : ℕ) (B x : ℝ) := curve (d+1) B x - curve d B x

/-- The reference B at x = 1 is exact. A single decoder must work for
every dimension on both sides of the cut, for every allowed error. -/
def decodes (d : ℕ) (B x ε : ℝ) : Prop :=
  ∃ cutoff : Set ℝ, ∀ j : ℕ, 2 ≤ j → ∀ u : ℝ, 0 < u → signal j u 1 = B →
    ∀ y : ℝ, |y - signal j u x| ≤ ε → (y ∈ cutoff ↔ j ≤ d)

structure Clock where
  d : ℕ
  valid : 2 ≤ d
  u : ℝ
  positive : 0 < u
  step : ℝ
  branch : step ∈ Ioo 0 Real.pi
  distinct : Real.cos (3*step) ≠ 1

def Clock.read (a : Clock) (n : ℕ) :=
  signal a.d a.u ((1-Real.cos (n*a.step))/2)

structure Shell (n : ℕ) where
  d : ℕ
  valid : 2 ≤ d
  u : ℝ
  positive : 0 < u
  axis : Fin n → ℍ
  unit : ∀ i, ‖axis i‖ = 1
  distinct : Function.Injective axis

def Shell.table {n : ℕ} (a : Shell n) (i j : Fin n) :=
  signal a.d a.u ((1-⟪a.axis i,a.axis j⟫_ℝ)/2)

def Shell.distance {n : ℕ} (a : Shell n) (i j : Fin n) :=
  Real.arcosh (1+a.u*(1-⟪a.axis i,a.axis j⟫_ℝ))

end ScalarProbe

open ScalarProbe in
/-- Solved U25 scalar-resolution. See `Theory.ScalarSeparation.solution` in `ScalarOptimum.lean`.

For scalar packets let P(d,u,x) = (1+ux)^(−2d), where d ≥ 2 is an integer,
u > 0 is the squared spatial radius on the unit hyperboloid and x is the
squared sine of half the time or angular separation. Fix the exact
reference return B = P(d,u,1) in (0,1). Write Fⱼ(x) = P(j,B^(−1/(2j))−1,x).
For any cut d and 0 < x < 1, prove a single reading with absolute error
at most ε distinguishes all j ≤ d from all j > d exactly when
2ε < F_{d+1}(x)−F_d(x). Prove this gap has a unique maximizing separation
x in (0,1) over the full interval [0,1]. -/
def scalarResolution : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ B ∈ Ioo (0:ℝ) 1,
    (∀ x ∈ Ioo (0:ℝ) 1, 0 < separation d B x ∧
      ∀ ε : ℝ, 0 ≤ ε → (decodes d B x ε ↔ 2*ε < separation d B x)) ∧
    ∃ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → separation d B y < separation d B x

/-- Solved U26 three-return-clock. See `Theory.ThreeReturns.solution` in `ThreeReturnClock.lean`.

With P from U25, sample one packet after n equal steps of unknown duration θ.
The nth return is P(d,u,(1−cos(nθ))/2). Assume 0 < θ < π and cos(3θ) ≠ 1
so that the first four phases including launch are distinct. Prove that
returns 1, 2 and 3 determine d, u and θ and hence all later returns.
Exhibit two different dimensions with the same first two readings and
different third readings. -/
def threeReturnClock : Prop :=
  (∀ a b : ScalarProbe.Clock, a.read 1 = b.read 1 → a.read 2 = b.read 2 →
    a.read 3 = b.read 3 → a.d = b.d ∧ a.u = b.u ∧ a.step = b.step ∧
      ∀ n, a.read n = b.read n) ∧
  ∃ a b : ScalarProbe.Clock, a.d ≠ b.d ∧ a.read 1 = b.read 1 ∧ a.read 2 = b.read 2 ∧
    a.read 3 ≠ b.read 3

/-- Solved U27 six-state-geometry. See `Theory.SixStateGeometry.solution` in `SixStateGeometry.lean`.

Place six distinct directions vᵢ on the unit three-sphere in ℝ⁴. At a
common unknown u > 0 measure all P(d,u,(1−vᵢ·vⱼ)/2), with unknown integer
d ≥ 2. Prove that any two such fits have the same d and the same labelled
hyperbolic distances arcosh(1+u(1−vᵢ·vⱼ)). Give a five-point ambiguity
changing both the dimension and the distance table. No center is supplied. -/
def sixStateGeometry : Prop :=
  (∀ a b : ScalarProbe.Shell 6, a.table = b.table →
    a.d = b.d ∧ a.distance = b.distance) ∧
  ∃ a b : ScalarProbe.Shell 5, a.table = b.table ∧ a.d ≠ b.d ∧ a.distance ≠ b.distance

/-! ## Emissions in the reduced droplet model -/

namespace DropletProbe
open MeasureTheory

/-- Norm of a projected vacancy with charge k, including the vacuum k = 0. -/
def column (N k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1),
    (-1:ℝ)^j * (Nat.factorial (N-k+j):ℝ) / ((N:ℝ)^j * Nat.factorial j)

def allowed (N : ℕ) (s : Finset (ℕ × ℕ)) :=
  ∀ z ∈ s, 2 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ N ∧ z.1-z.2 ≠ 1

def moment (μ : Measure ℝ) (i : ℕ) := ∫ x, x^i ∂μ

/-- The radial variable is |z|². A gain per order absorbs all
charge-independent normalizations of the corresponding probe. -/
def fits (N : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∃ μ : Measure ℝ, ∃ g : ℕ → ℝ, (∀ᵐ x ∂μ, 0 ≤ x) ∧
    (∀ j : ℕ, Integrable (fun x => x^j) μ ∧ 0 < moment μ j) ∧ (∀ q, 0 < g q) ∧
    ∀ z ∈ s, g z.2 * (moment μ (N-z.1+z.2) / moment μ (N-z.1)) =
      column N (z.1-z.2) / column N z.1

end DropletProbe

open DropletProbe in
/-- Solved U28 droplet-moment-threshold. See `Theory.Droplet.MomentFit.solution` in `DropletThreshold.lean`.

For 2 ≤ q ≤ k ≤ N with k−q ≠ 1, the projected vacancy power in units
depending only on q is H_{k−q}/H_k, with
H_k = ∑_{j=0}^k (−1)^j (N−k+j)!/(N^j j!). Include the vacuum endpoint.
Can one positive measure on x = |z|² ≥ 0, with finite positive moments
Mⱼ of every order, fit the selected powers as g_q M_{N−k+q}/M_{N−k}
for one positive gain per order? Prove or refute these sharp thresholds.
Every set fits at ranks 2 through 6, but at most seven readings suffice
to rule out a fit at rank 7. One reading always fits. Every pair fits
below rank 26, where the pair (6,2), (5,2) first rules out a fit. -/
def dropletMomentThreshold : Prop :=
  (∀ N : ℕ, 2 ≤ N → ∀ s, allowed N s →
    (N ≤ 6 ∨ s.card ≤ 1 ∨ (N < 26 ∧ s.card ≤ 2)) → fits N s) ∧
  (∃ s, allowed 7 s ∧ s.card ≤ 7 ∧ ¬fits 7 s) ∧
  ¬fits 26 {(6,2),(5,2)}

namespace HeightProbe

/-- A normalized radial matrix element. The window for an emission
of order q has exponent q+2. Exponent zero gives a constant factor. -/
structure Window where
  degree : ℕ
  exponent : ℕ

def Window.value (w : Window) (h : ℝ) :=
  (∫ x : ℝ in Ioi 0, x^w.degree * Real.exp (-x) *
    ((1+x/h^2)⁻¹)^w.exponent) / (Nat.factorial w.degree : ℝ)

def Window.loss (w : Window) := (w.exponent:ℝ)*(w.degree+1:ℝ)

/-- A product of a direct and a split emission contains three windows. -/
structure Term where
  coeff : ℝ
  a : Window
  b : Window
  c : Window

def Term.loss (t : Term) := t.a.loss + t.b.loss + t.c.loss

structure Product where
  terms : List Term
  balanced : (terms.map Term.coeff).sum = 1

def Product.value (p : Product) (h : ℝ) :=
  (p.terms.map (fun t => t.coeff * (t.a.value h * t.b.value h * t.c.value h))).sum

def Product.slope (p : Product) := (p.terms.map (fun t => -t.coeff*t.loss)).sum
def Product.budget (p : Product) := (p.terms.map (fun t => |t.coeff| * (1+t.loss)^2)).sum

def distinguish (P ε : ℝ) : Prop :=
  Disjoint (Icc (P-ε) (P+ε)) (Icc (1-ε) (1+ε))

end HeightProbe

open HeightProbe in
/-- Solved U29 finite-height-resolution. See `Theory.RadialEnvelope.solution` in `RadialResolution.lean`.

In the droplet detector compare the products of one direct and one split
amplitude for the two assignments of incoming charges. Normalize each
product to one at infinite height. Model each by a finite signed sum
of terms b W₁W₂W₃ with ∑ b = 1 and
W_{m,p}(h) = ∫₀^∞ x^m exp(−x)(1+x/h²)^(−p) dx / m!, m,p ≥ 0 integers.
A probe of order q uses p = q+2. For each term set L = ∑ᵢ pᵢ(mᵢ+1).
Let c > 0 be the difference of the two slopes −∑ bL, and let M be one
plus the sum of |b|(1+L)² over both products. For h > 0 with h² ≥ 16M,
prove both products are nonzero and their squared ratio P satisfies
|P−1−2c/h²| ≤ E = 2000M²/h⁴. For absolute error ε on either hypothesis,
certify separation from the far-field value 1 if 2ε < 2c/h²−E and
indistinguishability for some allowed observation if 2ε ≥ 2c/h²+E. -/
def finiteHeightResolution : Prop :=
  ∀ X Y : HeightProbe.Product, 0 < X.slope - Y.slope →
    let c := X.slope - Y.slope
    let M := 1 + X.budget + Y.budget
    ∀ h : ℝ, 0 < h → 16*M ≤ h^2 →
      let P := (X.value h / Y.value h)^2
      let E := 2000*M^2/h^4
      X.value h ≠ 0 ∧ Y.value h ≠ 0 ∧ |P-1-2*c/h^2| ≤ E ∧
      ∀ ε : ℝ, 0 ≤ ε →
        (2*ε < 2*c/h^2-E → distinguish P ε) ∧
        (2*c/h^2+E ≤ 2*ε → ¬distinguish P ε)

/-! ## Finite precision for moving and gravitating clocks -/

namespace MovingProbe

/-- One normal Jacobi channel. A and B are the two fundamental solutions.
The launch direction and speed are fixed by the choice of channel. -/
structure Run (h : ℝ) where
  K : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  t : ℝ
  time : t ∈ Icc h (2*h)
  start : A 0 = 1 ∧ B 0 = 0 ∧ v 0 = 0 ∧ w 0 = 1
  bounded : ∀ s ∈ Icc 0 (2*h), |K s| ≤ 1
  variation : ∀ s ∈ Icc 0 (2*h), ∀ r ∈ Icc 0 (2*h), |K s-K r| ≤ |s-r|
  motion : ∀ s ∈ Icc 0 (2*h), HasDerivAt A (v s) s ∧ HasDerivAt B (w s) s ∧
    HasDerivAt v (-(K s)*A s) s ∧ HasDerivAt w (-(K s)*B s) s

abbrev Report := ℝ × ℝ

/-- Observations are in units of −log(probability)/π. -/
def Run.reports {h : ℝ} (r : Run h) (ε : ℝ) (x : Report) : Prop :=
  let C := r.A r.t ^ 2 + r.B r.t ^ 2
  |x.1-C| ≤ ε ∧ |x.2-(C+1+2*r.B r.t)| ≤ ε

def density {h : ℝ} (rest tilted : Run h) := tilted.K 0 - 4*rest.K 0

def succeeds (h ε R : ℝ) : Prop :=
  ∃ f : Report → Report → ℝ, ∀ a b : Run h, ∀ x y, a.reports ε x → b.reports ε y →
    |f x y - density a b| ≤ R

end MovingProbe

/-- Solved U30 moving-clock-density. See `Theory.JacobiBounds.solution` in `JacobiAmbiguity.lean`.

Two independent scalar Jacobi probes at rest and in the oblique launch
of the spherical model read the density combination K₂(0)−4K₁(0).
In each channel |K| ≤ 1 and K is 1-Lipschitz on [0,2h]. Let A,B solve
y″ = −Ky with initial data (1,0) and (0,1). At an unknown time t in [h,2h]
read A(t)²+B(t)² and A(t)²+B(t)²+1+2B(t), in units of −log(probability)/π.
For 0 < h ≤ 1/1000 and absolute error ε in [0,h²] per cost, prove the
sharp order r = h+ε/h². Construct a decoder with worst error at most
4096r and prove no decoder can guarantee error at most r/1000000. -/
def movingClockDensity : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1/1000 → ∀ ε ∈ Icc (0:ℝ) (h^2),
    let r := h + ε/h^2
    MovingProbe.succeeds h ε (4096*r) ∧ ¬MovingProbe.succeeds h ε (r/1000000)

namespace ExpandingProbe

/-- The source fractions are fixed by the two calibrated spin preparations. -/
structure Parameters where
  κ : ℝ
  Λ : ℝ
  k : ℝ
  matter : κ ∈ Icc 2 4
  vacuum : |Λ| ≤ 1/100
  curvature : |k| ≤ 1/100

def Parameters.speedSq (p : Parameters) (a : ℝ) :=
  (p.κ*(18/25*a+7/25) + p.Λ*a^4)/3 - p.k*a^2

/-- The independent variable is conformal time. No coordinate times
are supplied to the observer. -/
structure History (p : Parameters) where
  a : ℝ → ℝ
  τ : ℝ → ℝ
  start : a 0 = 1 ∧ τ 0 = 0
  evolves : ∀ x ∈ Icc (0:ℝ) (1/4), a x ∈ Icc 1 2 ∧
    HasDerivAt a (Real.sqrt (p.speedSq (a x))) x ∧ HasDerivAt τ (a x) x

def times (x : Fin 3 → ℝ) :=
  ∀ i, x i ∈ Icc ((2*(i.val:ℝ)+1)/32) ((2*(i.val:ℝ)+2)/32)

def fringe (p x : ℝ) := 1-2*p*(1-p)*(1-Real.cos x)

def close {p q : Parameters} (A : History p) (B : History q) (x y : Fin 3 → ℝ) (ε : ℝ) :=
  ∀ i, |fringe (7/25) (x i) - fringe (7/25) (y i)| ≤ ε ∧
    |fringe (24/25) (3/4*A.τ (x i)) - fringe (24/25) (3/4*B.τ (y i))| ≤ ε

end ExpandingProbe

open ExpandingProbe in
/-- Solved U31 three-constant-recovery. See `Theory.ExpandingHistory.solution` in `ThreeConstantRecovery.lean`.

Can two gravitating clocks distinguish matter coupling κ, vacuum term Λ
and spatial curvature k with a uniform linear error bound? Take 2 ≤ κ ≤ 4,
|Λ|,|k| ≤ 1/100. In conformal time x in [0,1/4] start at a = 1, τ = 0
and solve τ′ = a, a′ = √((κ(18a/25+7/25)+Λa⁴)/3−ka²), with 1 ≤ a ≤ 2.
Prove existence for every parameter triple. Take one unknown time in
each of [1,2]/32, [3,4]/32 and [5,6]/32. At each observe the two returns
F(7/25,x), F(24/25,3τ/4), where F(p,z)=1−2p(1−p)(1−cos z).
Prove that whenever two such six-entry tables differ by at most ε
per entry, even with different event times, the sum of absolute changes
in κ, Λ and k is at most Cε for one finite C independent of both fits. -/
def threeConstantRecovery : Prop :=
  (∀ p : Parameters, Nonempty (History p)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ p q : Parameters, ∀ A : History p, ∀ B : History q,
    ∀ x y, times x → times y → ∀ ε : ℝ, 0 ≤ ε → ExpandingProbe.close A B x y ε →
      |p.κ-q.κ| + |p.Λ-q.Λ| + |p.k-q.k| ≤ C*ε

end UnsolvedTargets
end
