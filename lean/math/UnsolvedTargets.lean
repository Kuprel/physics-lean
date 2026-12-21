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

/-! ## Infrared Yang–Mills theory and the large-rank limit

As in the mass-gap question, parameters denote data of the specified
theories. They must be instantiated by the constructions in the question.
An arbitrary function satisfying a predicate does not solve the problem.
-/

namespace Infrared

/-- Time index, index into the chosen periods, lattice cutoff index.
The rightmost limit is taken first. -/
abbrev Box := ℕ × ℕ × ℕ

def late : Filter Box := (atTop : Filter ℕ).curry (atTop.curry atTop)

structure Wall where
  /-- Twice the unit spatial loss of the energy pair. -/
  total : Box → ℝ
  /-- Optimal odd prediction scores as the slab position varies,
  at the given physical half-width. -/
  scores : Box → ℕ → Set ℝ

def Wall.captures (p : Wall) (D ε : ℝ) (x : Box) : Prop :=
  0 < p.total x ∧ ∃ w : ℕ, 0 < w ∧ (2*(w:ℝ))^2 ≤ D*(2+2*(x.1:ℝ)) ∧
    ∃ q ∈ p.scores x w, ε*p.total x ≤ q

end Infrared

-- G ranges over compact matrix groups with simple Lie algebra. M g is the
-- type of matched refinements. I is the subtype of spatial axes. Use the
-- energy insertion and Wilson integral in CheckOddProjection.lean.
-- U24 odd-wall-localization
def oddWallLocalization {G I : Type*} {M : G → Type*}
    (wall : ∀ g, M g → I → Infrared.Wall) : Prop :=
  ∀ g, ∃ m : M g, ∃ i : I, ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
    ∃ᶠ x in Infrared.late, (wall g m i).captures D ε x

-- R g consists of Wilson constructions with perturbative matching.
-- Test includes every arity, token list and separated point tuple.
-- Evaluate the fixed-period continuum table before varying the period.
-- U25 wilson-volume-uniqueness
def wilsonVolumeUniqueness {G : Type*} {R : G → Type*}
    {Test : ∀ g, R g → Type*}
    (read : ∀ g (r : R g), Test g r → ℕ → ℂ) : Prop :=
  ∀ g, Nonempty (R g) ∧ ∀ (r : R g) (p : Test g r),
    ∃ z : ℂ, Tendsto (read g r p) atTop (𝓝 z)

-- M consists of matched pure SU(3) refinements and vacuum sectors.
-- S is the physical Hamiltonian spectrum in that sector. ρ is the
-- connected trace spectral measure in invariant mass, not mass squared.
open MeasureTheory in
-- U26 lightest-scalar-glueball
def lightestScalarGlueball {M : Type*} (S : M → Set ℝ) (ρ : M → Measure ℝ) : Prop :=
  ∃ m : M, ∃ μ η : ℝ, 0 < μ ∧ 0 < η ∧ 0 ∈ S m ∧ S m ⊆ Ici 0 ∧
    IsLeast (S m ∩ Ioi 0) μ ∧ 0 < ρ m {μ} ∧ ρ m {μ} ≠ ⊤ ∧
    ρ m (Iio μ) = 0 ∧ ρ m (Ioo μ (μ+η)) = 0

namespace Infrared

/-- Rectangular fundamental Wilson expectations. The four arguments
are the period, cutoff, and the two side lengths in links. -/
structure Loops where
  denominator : ℕ → ℕ
  W : ℕ → ℕ → ℕ → ℕ → ℝ

def Loops.positive (p : Loops) (R T v k : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ 1 → j ≤ 1 →
    0 < p.W v k (R*p.denominator k+i) (T*p.denominator k+j)

def Loops.force (p : Loops) (R T v k : ℕ) : ℝ :=
  let d := p.denominator k
  let w := fun i j => p.W v k (R*d+i) (T*d+j)
  (d:ℝ)^2 * Real.log ((w 1 0*w 0 1)/(w 0 0*w 1 1))

/-- Removing the cutoff, then taking infinite volume. -/
def infiniteBox (w : ℕ → ℕ → ℝ) (z : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ᶠ v in atTop, Tendsto (w v) atTop (𝓝 (b v))) ∧
    Tendsto b atTop (𝓝 z)

def Loops.staticForce (p : Loops) (R : ℕ) (z : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ᶠ T in atTop,
    (∀ᶠ v in atTop, ∀ᶠ k in atTop, p.positive R T v k) ∧
    infiniteBox (p.force R T) (f T)) ∧ Tendsto f atTop (𝓝 z)

end Infrared

-- Use fundamental SU(3) loops in a matched pure Wilson family at θ = 0.
-- U27 confining-string-force
def confiningStringForce {M : Type*} (loops : M → Infrared.Loops) : Prop :=
  ∃ m : M, Tendsto (loops m).denominator atTop atTop ∧
    ∃ F : ℕ → ℝ, (∀ R, 0 < R → (loops m).staticForce R (F R)) ∧
    ∃ σ : ℝ, 0 < σ ∧ Tendsto F atTop (𝓝 σ) ∧
      Tendsto (fun R : ℕ => (R:ℝ)^2 * (F R-σ)) atTop (𝓝 (Real.pi/12))

namespace Infrared

def evenExpansion (f c : ℕ → ℝ) : Prop :=
  ∀ h : ℕ, Tendsto (fun N : ℕ => (N:ℝ)^(2*h) *
    (f N - ∑ j ∈ Finset.range (h+1), c j / (N:ℝ)^(2*j))) atTop (𝓝 0)

end Infrared

-- Each m is a family of matched SU(N) runs in a common physical unit.
-- Probe k ranges over k-tuples of loops with positive flow times.
-- The observable is the connected cumulant of normalized real traces.
-- U28 planar-wilson-expansion
def planarWilsonExpansion {M : Type*} {Probe : ℕ → Type*}
    (cumulant : M → ∀ k, Probe k → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ m : M, ∃ f c : ∀ k, Probe k → ℕ → ℝ,
    (∀ k, 0 < k → ∀ p : Probe k,
      (∀ N, 2 ≤ N → Infrared.infiniteBox (cumulant m k p N) (f k p N)) ∧
      Infrared.evenExpansion (fun N => (N:ℝ)^(2*(k-1))*f k p N) (c k p)) ∧
    (∃ p : Probe 2, 0 < c 2 p 0) ∧ (∃ p : Probe 1, c 1 p 1 ≠ 0) ∧
    (∃ p : Probe 3, c 3 p 0 ≠ 0)

/-! ## Gauge theory, black holes and nonlinear anti-de Sitter dynamics -/

-- P N is a matched pure SU(N) model, B N a continuum massive deformation
-- of the supersymmetric theory, both calibrated to the same flow scale.
-- Test N covers all separated smeared gauge correlations. Pair N covers
-- translated connected autocorrelations of real local gauge probes.
-- U29 massive-adjoint-decoupling
def massiveAdjointDecoupling {P B Test Pair : ℕ → Type*}
    (mass : ∀ N, B N → ℝ)
    (pureRead : ∀ N, P N → Test N → ℂ) (heavyRead : ∀ N, B N → Test N → ℂ)
    (corr : ∀ N, B N → Pair N → ℝ → ℂ) : Prop :=
  ∀ N, 2 ≤ N → ∃ p : P N, ∃ b : ℕ → B N,
    Tendsto (mass N ∘ b) atTop atTop ∧
    (∀ w, Tendsto (fun j => heavyRead N (b j) w) atTop (𝓝 (pureRead N p w))) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧
      ∀ᶠ j in atTop, ∀ t ≥ t₀, ‖corr N (b j) w t‖ ≤ C*Real.exp (-δ*t)

namespace AdSCharges

def chamber (τ : ℂ) := 0 < τ.im ∧ 0 ≤ τ.re ∧ τ.re ≤ 1/2 ∧ 1 ≤ ‖τ‖
def corner : ℂ := ⟨1/2, Real.sqrt 3/2⟩

end AdSCharges

-- S τ consists of the dimensions of unprotected scalar singlet
-- superconformal primaries with nonzero coefficient in the stress
-- multiplet bottom-component OPE of the SU(2) theory at τ.
-- U30 self-dual-scalar-maximum
def selfDualScalarMaximum (S : ℂ → Set ℝ) : Prop :=
  ∃ d : ℂ → ℝ, IsLeast (S AdSCharges.corner) (d AdSCharges.corner) ∧
    ∀ τ, AdSCharges.chamber τ → IsLeast (S τ) (d τ) ∧
      (τ ≠ AdSCharges.corner → d τ < d AdSCharges.corner)

namespace AdSCharges

/-- Twice the three R charges and twice the two angular momenta. -/
abbrev QuantumNumbers := Fin 5 → ℤ

def density (i : Fin 5) : ℝ := if i.val < 3 then 3/4 else 5/4

def window (N : ℕ) (δ : ℝ) (q : QuantumNumbers) : Prop :=
  ∀ i, |(q i:ℝ)/(2*(N:ℝ)^2)-density i| ≤ δ

end AdSCharges

-- states N lists the joint charges of an orthonormal basis of the exact
-- 1/16-BPS space, with multiplicity. Both parities contribute positively.
open AdSCharges in
-- U31 ads-black-hole-degeneracy
def adsBlackHoleDegeneracy {Basis : ℕ → Type*} (states : ∀ N, Basis N → QuantumNumbers) : Prop :=
  ∃ count : ℕ → ℝ → ℕ,
    (∀ N, 2 ≤ N → ∀ δ : ℝ, 0 < δ →
      Nonempty ({v // window N δ (states N v)} ≃ Fin (count N δ))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo (0:ℝ) δ₀,
      ∀ᶠ N in atTop, 0 < count N δ ∧
        |Real.log (count N δ : ℝ)/(N:ℝ)^2 - Real.pi*Real.sqrt 7/2| < ε
namespace AdSDynamics

abbrev Field := ℝ × ℝ → ℝ

def radial (f : Field) (t x : ℝ) := deriv (fun y => f (t,y)) x
def temporal (f : Field) (t x : ℝ) := deriv (fun u => f (u,x)) t

/-- Smooth extensions in the compact coordinate x. The scalar equals
cos(x)^4 times ψ. Π is the rescaled scalar velocity. -/
structure Evolution where
  A : Field
  δ : Field
  ψ : Field
  velocity : Field
  -- The typed top is smooth regularity, below the analytic order.
  smooth : ∀ f ∈ [A,δ,ψ,velocity], ContDiff ℝ (⊤ : ℕ∞) f

namespace Evolution
open Real
variable (s : Evolution)

def phi : Field := fun z => cos z.2 ^ 4 * s.ψ z
def speed : Field := fun z => s.A z * Real.exp (-s.δ z)
def flux : Field := fun z => tan z.2 ^ 3 * s.speed z * radial s.phi z.1 z.2

def solves (T : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T,
    s.δ (t,0) = 0 ∧ s.A (t,0) = 1 ∧ s.A (t,π/2) = 1 ∧
    (∀ x ∈ Icc (0:ℝ) (π/2), 0 < s.A (t,x) ∧
      ∀ f ∈ [s.A,s.δ,s.ψ,s.velocity], f (t,-x) = f (t,x)) ∧
    ∀ x ∈ Ioo (0:ℝ) (π/2),
      let e := (radial s.phi t x)^2 + (s.velocity (t,x))^2
      temporal s.phi t x = s.speed (t,x)*s.velocity (t,x) ∧
      (tan x)^3 * temporal s.velocity t x = radial s.flux t x ∧
      radial s.A t x = (2+2*sin x^2)/(sin x*cos x)*(1-s.A (t,x)) -
        sin x*cos x*s.A (t,x)*e ∧
      radial s.δ t x = -sin x*cos x*e

def small (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) (π/2), 99/100 ≤ s.A (0,x) ∧
    ∀ i ≤ k, |iteratedDeriv i (fun y => s.ψ (0,y)) x| +
      |iteratedDeriv i (fun y => s.velocity (0,y)) x| ≤ ε

end Evolution
end AdSDynamics

-- Spherical Einstein equations with a real massless scalar in five
-- spacetime dimensions. The test approaches the trapping threshold
-- within a chart that stays regular up to and including the final time.
-- U32 nonlinear-ads-concentration
def nonlinearAdSConcentration : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∃ s : AdSDynamics.Evolution,
    s.solves T ∧ s.small k ε ∧ ∃ x ∈ Ioo (0:ℝ) (Real.pi/2), s.A (T,x) < ε

end UnsolvedTargets
