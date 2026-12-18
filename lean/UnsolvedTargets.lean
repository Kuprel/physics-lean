import FromAxioms.AreaCapacity
import FromAxioms.NoisyBell
import FromAxioms.Measurement
import FromAxioms.Charges
import FromAxioms.ManyBitPauli

/-!
# Unsolved research targets

Numbers follow MATH UNSOLVED then PHYSICS UNSOLVED in todo.txt. Entries marked
Solved retain their definitions so later proofs can check the original claims.
There are no proofs of the targets here. A target may be false.

When a physical model has not been formalized, the arguments specify where its
data enter the mathematical test. For example, a spectrum has to come from
the named theory, and a probability has to come from the proposed experiment.
Producing these data from the assumptions in todo.txt is part of the problem.
The arguments cannot be freely chosen to force the desired conclusion.
-/

open FromAxioms Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace UnsolvedTargets

/-! ## Areas and records -/

-- In one model, S indexes isolated spherical sources, with vacuum energy zero.
def gravitationalCoupling {S : Type} (energy : S → ℝ) (acc : S → ℝ → ℝ) : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ s, 0 < energy s →
    Tendsto (fun r : ℝ => r^2 * acc s r) atTop (𝓝 (G * energy s))

-- Solved. On an acyclic network an integral flow routes the independent bits.
def jointRecords {n : ℕ} (o : Fin n) (bits : Fin n → ℕ) (cap : Fin n → Fin n → ℕ) : Prop :=
  (∃ f : Fin n → Fin n → ℕ, (∀ i j, f i j ≤ cap i j) ∧ (∀ j, f o j = 0) ∧
    ∀ i, i ≠ o → (∑ j, f i j) = bits i + ∑ j, f j i) ↔
  ∀ s : Finset (Fin n), o ∉ s →
    (∑ i ∈ s, bits i) ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, cap i j

-- R.reads is obtained from the lab tests in the diamond.
def diamondBound (R : AreaCapacity.Region) (A G h : ℝ) : Prop :=
  0 < G → 0 < h → 0 ≤ A → ∀ w, 0 < w → R.reads w → Real.log w ≤ A / (4 * G * h)

-- Include the first cut points. Paths start in the interior. A parameter in [0,1) covers the full future path.
def sheetCoverage {Event : Type} (paths : Set (ℝ → Event)) (sheet : Set Event) : Prop :=
  ∀ γ ∈ paths, ∃ t ∈ Ico (0 : ℝ) 1, γ t ∈ sheet

-- R.available must be derived from the coupled evolution including radiation.
def capture (R : AreaCapacity.Region) (G M r : ℝ) : Prop :=
  0 < G → 0 < M → 2 * G * M < r → AreaCapacity.Capturable R G (4 * Real.pi * r^2)

-- Solved. Loss and total initial correlations are evaluated on finer partitions.
def correlatedBaths (loss corr : ℕ → ℝ) (G h m₀ M C D : ℝ) : Prop :=
  0 < G → 0 < h → 0 < m₀ → m₀ < M → (∀ n, corr n ≤ C) →
  Tendsto loss atTop (𝓝 D) → D ≤ 4 * Real.pi * G * (M^2 - m₀^2) / h + C

-- Refuted for a local reset in LocalResetCheck.local_target_fails. I is the classical mutual information of the actual decoder.
def imperfectDecoding (w : ℕ) (ε I ΔA G h : ℝ) : Prop :=
  let binary := -ε * Real.log ε - (1-ε) * Real.log (1-ε)
  2 ≤ w → ε ∈ Icc (0 : ℝ) 1 → 0 < G → 0 < h →
    Real.log w - binary - ε * Real.log ((w : ℝ)-1) ≤ I ∧ I ≤ ΔA / (4 * G * h)

-- s is area in units of 4 G ℏ. W counts operationally readable states.
def saturation (s : ℕ → ℝ) (W : ℕ → ℕ) : Prop :=
  Tendsto s atTop atTop ∧ (∀ n, 0 < W n ∧ Real.log (W n) ≤ s n) ∧
  Tendsto (fun n => Real.log (W n) / s n) atTop (𝓝 1)

/-! ## Finite systems -/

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

-- 02. S is the von Neumann entropy of each reduced density matrix.
def zhangYeung (S : Finset (Fin 4) → ℝ) : Prop :=
  let I := fun (a b : Fin 4) => S {a} + S {b} - S {a,b}
  let J := fun (a b c : Fin 4) => S {a,c} + S {b,c} - S {c} - S {a,b,c}
  I 0 1 ≤ 2 * J 0 1 2 + J 0 2 1 + J 1 2 0 + J 0 1 3 + I 2 3

-- 09. Build the copy state by regrouping the tensor factors by laboratory.
abbrev Copies (m n k : ℕ) := (Fin k → Fin m) × (Fin k → Fin n)
def copies {m n : ℕ} (ρ : Mat (Fin m × Fin n)) (k : ℕ) : Mat (Copies m n k) :=
  Matrix.of fun i j => ∏ r, ρ (i.1 r, i.2 r) (j.1 r, j.2 r)

def povm {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ} (E : Fin a → Mat ι) : Prop :=
  (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1

open scoped Kronecker in
def manyCopyNonlocality : Prop :=
  ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ¬Locc.Separable ρ →
    ∃ k X Y A B : ℕ, 0 < k ∧ 0 < X ∧ 0 < Y ∧
      ∃ E : Fin X → Fin A → Mat (Fin k → Fin m),
      ∃ F : Fin Y → Fin B → Mat (Fin k → Fin n),
        (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
        ¬localTable (fun x y a b => ((copies ρ k * (E x a ⊗ₖ F y b)).trace).re)

-- 03. The d times projector has entry one exactly on pairs of diagonal indices.
def wernerTest (d : ℕ) : Mat (Fin d × Fin d) :=
  1 - Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then (1/2 : ℂ) else 0

def wernerEndpoint : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 ≤ n →
  ∀ x : Copies d d n → ℂ, (∑ i, ‖x i‖^2) = 1 →
    (∃ u v u' v' : (Fin n → Fin d) → ℂ, ∀ i j, x (i,j) = u i * v j + u' i * v' j) →
    0 ≤ (∑ i, ∑ j, star (x i) * copies (wernerTest d) n i j * x j).re

-- 08. fidelity q n k consists of attainable entanglement fidelities for unassisted codes.
def depolarizing (fidelity : ℝ → ℕ → ℕ → Set ℝ) : Prop :=
  let good := fun q : ℝ => ∃ r : ℝ, 0 < r ∧ ∃ k : ℕ → ℕ, ∃ f : ℕ → ℝ,
    (∀ᶠ n in atTop, r * n ≤ k n ∧ f n ∈ fidelity q n (k n)) ∧ Tendsto f atTop (𝓝 1)
  sSup {q : ℝ | q ∈ Icc (0 : ℝ) (3/4) ∧ good q} = 1/4

/-! ## Measurement and holography -/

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

-- 25. Take 3L/(2G) ≥ 1. Modes are restricted to the common invariant domain. B and O act on boundary and bulk.
def virasoro {D : Type} [AddCommGroup D] [Module ℝ D] (modes : ℤ → D → D) (c : ℝ) : Prop :=
  ∀ m n : ℤ, ∀ v, modes m (modes n v) - modes n (modes m v) =
    ((m : ℝ) - n) • modes (m+n) v +
    (if m+n = 0 then (c / 12 * ((m : ℝ)^3 - m)) • v else 0)

def boundaryCode {D H K : Type} [AddCommGroup D] [Module ℝ D]
    (L G : ℝ) (left right : ℤ → D → D)
    (wedge : Set (K → K)) (interval : Set (H → H)) (isometries : Set (K → H))
    (centralCharge : ℝ) : Prop :=
  centralCharge = 3 * L / (2 * G) ∧ virasoro left centralCharge ∧
  virasoro right centralCharge ∧ (∀ i j v, left i (right j v) = right j (left i v)) ∧
  ∃ V ∈ isometries, ∀ O ∈ wedge, ∃ B ∈ interval, ∀ x, B (V x) = V (O x)

-- 04. Coordinates enumerate the nonempty unions with a common cutoff.
def areaInequalities {n : ℕ} (rt hrt : Set (Fin (2^n - 1) → ℝ)) : Prop :=
  ∀ c : Fin (2^n - 1) → ℝ, (∀ a ∈ rt, 0 ≤ ∑ i, c i * a i) →
    ∀ a ∈ hrt, 0 ≤ ∑ i, c i * a i

-- 30. Use the two independently defined physical spaces at fixed N and matched couplings.
def duality {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {Obs Src : Type}
    (Ω : H) (ω : K) (U : ℝ → H → H) (V : ℝ → K → K) (A : Obs → H → H)
    (B : Obs → K → K) (Z W : Src → ℂ) : Prop :=
  ∃ T : H ≃ₗᵢ[ℂ] K, T Ω = ω ∧ (∀ t x, T (U t x) = V t (T x)) ∧
    (∀ i x, T (A i x) = B i (T x)) ∧ ∀ j, Z j = W j

-- 26. The readable code sizes are computed in the same expanding geometry.
def cosmologicalHorizon (reads : ℕ → Prop) (G h H : ℝ) : Prop :=
  0 < G → 0 < h → 0 < H → ∀ n, 0 < n → reads n → Real.log n ≤ Real.pi / (G * h * H^2)

/-! ## Measured inputs and fields -/

-- M p q contains just the models satisfying the 26 sources and cone conditions.
def dimension (M : ℕ → ℕ → Type) : Prop :=
  ∀ p q, 0 < p → 0 < q → Nonempty (M p q) → p = 3 ∧ q = 1

-- M is the class of models using the common lab protocol. Time is in gap units.
def distinctModels {M : Type} (E : M → Fin 3 → ℝ) (prob : M → ℝ → ℝ) : Prop :=
  let ratio := fun m => (E m 2 - E m 0) / (E m 1 - E m 0)
  ∃ a b, StrictMono (E a) ∧ StrictMono (E b) ∧ ratio a ≠ ratio b ∧
    ∃ t : ℝ, 0 < t ∧ prob a t ≠ prob b t

-- Solved. Use the mixing matrices arising from the allowed nondegenerate Yukawa pairs.
def cpQuartet {n : ℕ} (V : Mat (Fin n)) : Prop :=
  ∃ i k j l, (V i j * V k l * star (V i l * V k j)).im ≠ 0

def families (mixing : (n : ℕ) → Set (Mat (Fin n))) : Prop :=
  ∀ n : ℕ, 0 < n →
    let castList := (List.replicate n (Charges.family (2/3) (-1))).flatten
    (Charges.Consistent castList ∧ ∃ V ∈ mixing n, cpQuartet V) ↔ 3 ≤ n

-- Solved. A nonzero Majorana term acquires twice the field's phase.
def neutrinoCharges : Prop :=
  (∀ u e, Charges.Consistent (Charges.familyWithNeutrino u e) →
    (∀ t : ℝ, Complex.exp ((2 * Charges.neutrino e * t : ℝ) * Complex.I) = 1) →
    Charges.neutrino e = 0 ∧ u = 2/3 ∧ e = -1) ∧
  ∃ u e, Charges.Consistent (Charges.familyWithNeutrino u e) ∧ Charges.neutrino e ≠ 0

-- 22. φ is arg det(Mu Md). The potential and dipole must come from the same theory.
def strongCP (V : Mat (Fin 3)) (φ limit : ℝ) (potential dipole : ℝ → ℝ → ℝ) : Prop :=
  cpQuartet V ∧ ∀ θ, (∃ a, IsMinOn (potential θ) univ a) ∧
    ∀ a, IsMinOn (potential θ) univ a →
      (∃ k : ℤ, θ + φ + a = 2 * Real.pi * k) ∧ |dipole θ a| ≤ limit

-- 29. Use the 3+1 dimensional spectrum with continuous-spin radius ρ and scalar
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

-- 16. G indexes all compact simple gauge groups. Construct YM g as the nontrivial
-- pure Yang–Mills theories on ℝ⁴ satisfying the Wightman axioms. Local fields
-- correspond to gauge-invariant polynomials in the curvature and its covariant
-- derivatives. Require the short-distance predictions of asymptotic freedom and
-- perturbative renormalization, including a stress tensor and an operator product
-- expansion with the predicted singularities. Use the Hamiltonian spectrum of
-- that same theory, with vacuum energy zero (Jaffe–Witten, §4).
def massGap {G : Type} (YM : G → Type*) (spec : (g : G) → YM g → Set ℝ) : Prop :=
  ∀ g, ∃ T : YM g, 0 ∈ spec g T ∧ spec g T ⊆ Ici 0 ∧ (∃ e ∈ spec g T, 0 < e) ∧
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint (spec g T) (Ioo 0 Δ)

-- 18. Colour acts on finite-energy asymptotic particles of the continuum theory.
def qcd {Group Particle : Type} (act : Group → Particle → Particle)
    (pion nucleon : ℝ → ℂ) (lo hi : ℚ) : Prop :=
  let mass := fun (C : ℝ → ℂ) (m : ℝ) =>
    (∀ᶠ t in atTop, C t ≠ 0) ∧ Tendsto (fun t => -Real.log ‖C t‖ / t) atTop (𝓝 m)
  (∀ g x, act g x = x) ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ mass pion a ∧ mass nucleon b ∧
    b / a ∈ Icc (lo : ℝ) (hi : ℝ)

-- 15. L indexes regularized theories, T reflection-positive continuum theories.
-- Test indexes all gauge-invariant smeared observables at the chosen charged mass.
def qed {L T Test : Type} (a volume force : L → ℝ) (r : ℝ)
    (lattice : L → Test → ℂ) (continuum : T → Test → ℂ) : Prop :=
  ∃ seq : ℕ → L, ∃ t : T, ∃ g : ℝ, 0 < g ∧
    Tendsto (a ∘ seq) atTop (𝓝 0) ∧ Tendsto (volume ∘ seq) atTop atTop ∧
    (∀ i, Tendsto (fun n => lattice (seq n) i) atTop (𝓝 (continuum t i))) ∧
    Tendsto (fun n => 4 * Real.pi * r^2 * |force (seq n)|) atTop (𝓝 g)

-- 07. Use the one-electron Pauli-Fierz dynamics at the fixed nucleus, with
-- smooth UV form factor χ. The allowed packets are smooth transverse photons.
-- create h t is creation with the freely propagated packet h at time t, on its
-- natural domain. below g is the spectral subspace strictly below ionization.
-- A list of length zero includes the dressed ground space. No photon-number
-- bound is assumed. The limits in H are strong limits.
def atomicScattering {H Packet : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : ℝ → ℝ → H ≃ₗᵢ[ℂ] H) (groundEnergy ionization : ℝ → ℝ)
    (below : ℝ → Submodule ℂ H) (create : Packet → ℝ → H → H) : Prop :=
  let eigen := fun (g E : ℝ) (v : H) => ∀ t : ℝ,
    U g t v = Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) • v
  let outgoing := fun (g : ℝ) (hs : List Packet) (v : H) (t : ℝ) =>
    U g (-t) (hs.foldr (fun h ψ => create h t ψ) (U g t v))
  ContDiff ℝ ⊤ χ → HasCompactSupport χ → χ 0 ≠ 0 →
  ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Ioo (0 : ℝ) ε, groundEnergy g < ionization g →
    (∃ v : H, v ≠ 0 ∧ eigen g (groundEnergy g) v) →
    (∀ E < ionization g, ∀ v : H, v ≠ 0 → eigen g E v → E = groundEnergy g) →
    (∀ hs v, eigen g (groundEnergy g) v → ∃ w, Tendsto (outgoing g hs v) atTop (𝓝 w)) ∧
    (Submodule.span ℂ {w | w ∈ below g ∧ ∃ hs v, eigen g (groundEnergy g) v ∧
      Tendsto (outgoing g hs v) atTop (𝓝 w)}).topologicalClosure = below g

-- 12. μ is the infinite-volume spin-flip symmetric critical Gibbs law of the
-- zero-field nearest-neighbor ferromagnet on ℤ³. Test the law of the entire
-- rescaled field on smooth compactly supported functions, using a single
-- normalizer. The limit at 0 from above includes every sequence of spacings.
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

def criticalIsing (μ : Measure Spins) [IsProbabilityMeasure μ] (f₀ : Test3) : Prop :=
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
    (∀ n (x : Fin n → Space3), Function.Injective x →
      Tendsto (fun a => ∫ σ, ∏ i, point a (x i) σ ∂μ) (𝓝[>] 0) (𝓝 (C n x))) ∧
    (∀ n (f : Fin n → Test3), Pairwise (fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) →
      Integrable (fun t => ∏ i, F t (f i)) ν ∧
      (∫ t, ∏ i, F t (f i) ∂ν) = ∫ x : Fin n → Space3, C n x * ∏ i, f i (x i)) ∧
    ∃ x : Fin 4 → Space3, Function.Injective x ∧
      let pair := fun i j => C 2 ![x i, x j]
      C 4 x ≠ pair 0 1 * pair 2 3 + pair 0 2 * pair 1 3 + pair 0 3 * pair 1 2

-- 19. One pair (scalar mass, portal coupling) must fit all independently fixed data.
def scalarMatter {n : ℕ} (allowed : Set (ℝ × ℝ)) (relic cross : ℝ × ℝ → ℝ)
    (power : ℝ × ℝ → Fin n → ℝ) (abundance : Set ℝ) (bands : Fin n → Set ℝ)
    (limit : ℝ → ℝ) : Prop :=
  ∃ p ∈ allowed, relic p ∈ abundance ∧ (∀ i, power p i ∈ bands i) ∧ cross p ≤ limit p.1

-- 20. η is the ratio predicted by evolving the coupled kinetic equations.
def baryonAsymmetry {P : Type} (allowed : Set P) (η : P → ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ p ∈ allowed, η p 0 = 0 ∧ ∃ x ∈ Icc lo hi, 0 < x ∧ Tendsto (η p) atTop (𝓝 x)

-- Classical null dust benchmark retained for CheckVacuumEnergy.lean.
def vacuumEnergy (H : ℝ → ℝ → ℝ) (response : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ 3 * h^2 ∈ Icc lo hi ∧
    ∀ shift, Tendsto (H shift) atTop (𝓝 h) ∧ response shift ≠ 0

-- 27. Derive the signed value Λeff, its estimate and the error bound at the
-- stated order independently of late-time acceleration data. The interval
-- [lo, hi] enters only in the comparison. See todo.txt for the physical inputs.
def cosmologicalConstantPrediction (Λeff estimate error lo hi : ℝ) : Prop :=
  0 < lo ∧ 0 ≤ error ∧ |Λeff - estimate| ≤ error ∧
    Icc (estimate - error) (estimate + error) ⊆ Icc lo hi

-- 28. Observable tests for the cosmological constant problem in todo.txt.
-- Scheme ranges over equivalent regulator and threshold matching prescriptions.
-- After a constant shift, H gives the late-time rate and newton the weak-field
-- coupling of each ordinary massive body, both as functions of the cutoff.
-- Derive the estimate of Λ_eff and its error independently of the interval.
-- The quantum bounds, absence of retuning, conservation and cosmic history
-- must be established from the same theory as required in todo.txt.
def cosmologicalConstant {Scheme Body : Type} [Nonempty Scheme] [Nonempty Body]
    (H : Scheme → ℝ → ℝ → ℝ) (newton : Scheme → ℝ → Body → ℝ → ℝ)
    (estimate error G lo hi : ℝ) : Prop :=
  0 < G ∧ ∃ h : ℝ, 0 < h ∧ cosmologicalConstantPrediction (3 * h^2) estimate error lo hi ∧
    ∀ scheme shift, Tendsto (H scheme shift) atTop (𝓝 h) ∧
      ∀ body, Tendsto (newton scheme shift body) atTop (𝓝 G)

/-! ## Quantum gravity -/

-- 23. p is the wave number magnitude. The constants must work at every regulator.
def dispersion {Reg : Type} (ω : Reg → ℝ → ℝ) (G h : ℝ) : Prop :=
  ∃ α C q₀ : ℝ, 0 ≤ C ∧ 0 < q₀ ∧ q₀ < 1 ∧ ∀ r p, 0 < p →
    let q := G * h * p^2
    0 < q → q ≤ q₀ → |ω r p ^ 2 / p^2 - 1 - α * q| ≤ C * q^2

-- Solved. Earlier outcome probabilities take both instrument settings as arguments.
def noInfluence {X Y A : Type} (p : X → Y → A → ℝ) :=
  ∀ x y y' a, p x y a = p x y' a

def orderTest {X Y A B : Type} (plusCoherent plusMixed : ℝ)
    (ab spaceA : X → Y → A → ℝ) (ba spaceB : Y → X → B → ℝ) : Prop :=
  plusCoherent ≠ plusMixed ∧ noInfluence ab ∧ noInfluence ba ∧
    noInfluence spaceA ∧ noInfluence spaceB

-- Finite packet benchmark retained for CheckShellEvaporation.lean.
-- The final isometry and entropy come from the sequential emission maps.
-- err n k is the supremum of trace distances over inputs and all k-packet subsets.
def evaporation (finalDim : ℕ → ℕ → ℕ) (maxEntropy : ℕ → ℕ → ℝ)
    (err : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ d, 2 ≤ d → (∀ᶠ n in atTop, finalDim d n = 1 ∧ maxEntropy d n = 0) ∧
    ∀ k, Tendsto (fun n => err d n k) atTop (𝓝 0)

-- 24. H is the full collapse sector. K includes soft modes in the original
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

-- 21. μ is supplied by the boundary rule. volume is evaluated on the evolved cell.
def entropyArrow {Ω : Type} (μ : ℕ → Set Ω → ℝ) (volume : ℕ → ℝ → Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧
    Tendsto (fun n => μ n {x | c * n ≤ Real.log (volume n (t n) x) -
      Real.log (volume n 0 x)}) atTop (𝓝 1)

/-! ## Quantum codes and many-body systems -/

open scoped Matrix Fin.CommRing

-- 01. The Bravyi-Kitaev threshold has the same Bloch coordinate 1/√7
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

def magicStateThreshold : Prop :=
  ∃ m : ℕ, ∃ U : ManyBitPauli.Register (m+1), Magic.clifford U ∧
    let σ := Magic.accepted U
    let A := Qubit.σx + Qubit.σy + Qubit.σz
    0 < σ.trace.re ∧ 3 * σ.trace.re < Real.sqrt 7 * (A * σ).trace.re

-- 05. Work over the binary field. For independent phase errors at 27/250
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
def toricCodeThreshold : Prop :=
  ∀ k : ℕ, 0 < k → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ D : Toric.Decoder (n+3), k * Toric.failureWeight D < 250 ^ (2 * (n+3)^2)

/-- Orthogonal projector onto the eigenvectors of A at a, or zero if absent. -/
def eigenProjector {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Mat ι) (a : ℂ) : Mat ι :=
  let E := LinearMap.ker (Matrix.toEuclideanLin (A - a • (1 : Mat ι)))
  Matrix.toEuclideanLin.symm E.starProjection.toLinearMap

-- 10. Each electron in the active Landau level has orbital spin S = flux/2.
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

def mooreReadGap : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ n : ℕ, 4 ≤ n → Even n →
    ∀ E : ℝ, 0 < E → ∀ ψ : MooreRead.Word n → ℂ,
      ψ ≠ 0 → MooreRead.alternating ψ →
      MooreRead.hamiltonian n *ᵥ ψ = (E : ℂ) • ψ → Δ ≤ E

-- 11. Index the tori by L = 8(n+1), so 7L²/8 = 56(n+1)². Include all spin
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
ground space. Positive trace and H - E I ≥ 0 certify that E is the lowest energy. -/
def hubbardDWaveOrder : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ E : ℝ,
      let H := Hubbard.hamiltonian n
      let P := eigenProjector H (E : ℂ)
      (H - (E : ℂ) • 1).PosSemidef ∧ 0 < P.trace.re ∧
      δ * (Hubbard.side n : ℝ)^4 * P.trace.re ≤ (P * Hubbard.pairObservable n).trace.re

/-! ## Proton decay and supersymmetric models -/

-- 17. The input table comes from Wilson gauge theory with u,d,s overlap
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
matrix element isolates W₀. Taking the lattice proton mass to zero sets
the continuum limit at fixed physical proton mass. -/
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
      0 < ‖W₀‖ / ‖A‖ ∧
      Tendsto (fun n => ‖(s n).transition 0 0‖ / ‖(s n).vacuum 0 0‖) atTop (𝓝 (‖W₀‖ / ‖A‖))

-- 06. Use a Jordan-Wigner representation of the 2L Majorana operators.
namespace Kitaev
open ManyBitPauli

def majorana {L : ℕ} (j : Fin L) (P : BitMat) : Register L :=
  piKron fun k => if k < j then Qubit.σz else if k = j then P else 1

def b {L : ℕ} (j : Fin L) := majorana j Qubit.σx
def c {L : ℕ} (j : Fin L) := majorana j Qubit.σy

/-- The successor wraps around the ring in the fermion variables. -/
def charge (L : ℕ) [NeZero L] (α : ℝ) : Register L :=
  ∑ j : Fin L, ((1 - (α : ℂ)) • b j + (Complex.I * α) • (b j * b (j + 1) * c j))

def hamiltonian (L : ℕ) [NeZero L] (α : ℝ) : Register L :=
  (1 / 2 : ℂ) • (charge L α)^2

/-- E is an attained spectral lower bound, including at degeneracies. -/
def ground (L : ℕ) [NeZero L] (α E : ℝ) : Prop :=
  let H := hamiltonian L α
  (H - (E : ℂ) • 1).PosSemidef ∧
    ∃ ψ : Bits L → ℂ, ψ ≠ 0 ∧ H *ᵥ ψ = (E : ℂ) • ψ

end Kitaev

def kitaevSupersymmetry : Prop :=
  ∃ αc : ℝ, 46 / 100 < αc ∧ αc < 47 / 100 ∧
    ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, Kitaev.ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < αc → 0 < e) ∧ (αc ≤ α → e = 0)

/-- A limit of measured values. The defining condition includes the existence
of the relevant integrals or traces and is required throughout a tail of the
filter, so no value is needed at a singular endpoint. -/
def observableLimit {α β : Type} [TopologicalSpace β]
    (l : Filter α) (value : α → β → Prop) (y : β) : Prop :=
  ∃ f : α → β, (∀ᶠ x in l, value x (f x)) ∧ Tendsto f l (𝓝 y)

-- 13. Ten traceless Hermitian matrices with the Euclidean chiral Pfaffian.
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

def ikktDirections : Prop :=
  ∃ R : Fin 10 → ℝ, (∀ i, 0 < R i) ∧ R 0 = R 1 ∧ R 1 = R 2 ∧
    (∀ i : Fin 10, 3 ≤ i.val → R i < R 2) ∧
    observableLimit (𝓝[>] (0 : ℝ))
      (fun ε => observableLimit atTop (fun n : ℕ => IKKT.profile (n+2) ε))
      (fun i => (R i : ℂ))

-- 14. For each N and μ > 0, levels N μ must enumerate the full U(N)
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
def bfssThermalEnergy (levels : ℕ → ℝ → ℕ → ℝ) : Prop :=
  observableLimit (𝓝[>] (0 : ℝ)) (fun T =>
    observableLimit (𝓝[>] (0 : ℝ)) (fun μ =>
      observableLimit atTop (fun (N : ℕ) (r : ℝ) =>
        0 < N ∧ ∃ E : ℝ, BFSS.thermalEnergy (levels N μ) T E ∧
          r = E / ((N : ℝ)^2 * T ^ (14 / 5 : ℝ))))) BFSS.coefficient

end UnsolvedTargets
end
