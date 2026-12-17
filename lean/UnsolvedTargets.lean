import FromAxioms.AreaCapacity
import FromAxioms.NoisyBell
import FromAxioms.Measurement
import FromAxioms.Charges

/-!
# Unsolved research targets

Numbered statements follow the Unsolved section of todo.txt. Entries marked
Solved retain their definitions while awaiting Lean proofs.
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

-- 05. S is the von Neumann entropy of each reduced density matrix.
def zhangYeung (S : Finset (Fin 4) → ℝ) : Prop :=
  let I := fun (a b : Fin 4) => S {a} + S {b} - S {a,b}
  let J := fun (a b c : Fin 4) => S {a,c} + S {b,c} - S {c} - S {a,b,c}
  I 0 1 ≤ 2 * J 0 1 2 + J 0 2 1 + J 1 2 0 + J 0 1 3 + I 2 3

-- 13. Build the copy state by regrouping the tensor factors by laboratory.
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

-- 09. The d times projector has entry one exactly on pairs of diagonal indices.
def wernerTest (d : ℕ) : Mat (Fin d × Fin d) :=
  1 - Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then (1/2 : ℂ) else 0

def wernerEndpoint : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 ≤ n →
  ∀ x : Copies d d n → ℂ, (∑ i, ‖x i‖^2) = 1 →
    (∃ u v u' v' : (Fin n → Fin d) → ℂ, ∀ i j, x (i,j) = u i * v j + u' i * v' j) →
    0 ≤ (∑ i, ∑ j, star (x i) * copies (wernerTest d) n i j * x j).re

-- 11. fidelity q n k consists of attainable entanglement fidelities for unassisted codes.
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

-- 08. Take 3L/(2G) ≥ 1. Modes are restricted to the common invariant domain. B and O act on boundary and bulk.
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

-- 10. Coordinates enumerate the nonempty unions with a common cutoff.
def areaInequalities {n : ℕ} (rt hrt : Set (Fin (2^n - 1) → ℝ)) : Prop :=
  ∀ c : Fin (2^n - 1) → ℝ, (∀ a ∈ rt, 0 ≤ ∑ i, c i * a i) →
    ∀ a ∈ hrt, 0 ≤ ∑ i, c i * a i

-- 21. Use the two independently defined physical spaces at fixed N and matched couplings.
def duality {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {Obs Src : Type}
    (Ω : H) (ω : K) (U : ℝ → H → H) (V : ℝ → K → K) (A : Obs → H → H)
    (B : Obs → K → K) (Z W : Src → ℂ) : Prop :=
  ∃ T : H ≃ₗᵢ[ℂ] K, T Ω = ω ∧ (∀ t x, T (U t x) = V t (T x)) ∧
    (∀ i x, T (A i x) = B i (T x)) ∧ ∀ j, Z j = W j

-- 14. The readable code sizes are computed in the same expanding geometry.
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

-- 04. φ is arg det(Mu Md). The potential and dipole must come from the same theory.
def strongCP (V : Mat (Fin 3)) (φ limit : ℝ) (potential dipole : ℝ → ℝ → ℝ) : Prop :=
  cpQuartet V ∧ ∀ θ, (∃ a, IsMinOn (potential θ) univ a) ∧
    ∀ a, IsMinOn (potential θ) univ a →
      (∃ k : ℤ, θ + φ + a = 2 * Real.pi * k) ∧ |dipole θ a| ≤ limit

-- 17. Use the 3+1 dimensional spectrum with continuous-spin radius ρ and scalar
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

-- 19. G indexes all compact simple gauge groups. Construct YM g as the nontrivial
-- pure Yang–Mills theories on ℝ⁴ satisfying the Wightman axioms. Local fields
-- correspond to gauge-invariant polynomials in the curvature and its covariant
-- derivatives. Require the short-distance predictions of asymptotic freedom and
-- perturbative renormalization, including a stress tensor and an operator product
-- expansion with the predicted singularities. Use the Hamiltonian spectrum of
-- that same theory, with vacuum energy zero (Jaffe–Witten, §4).
def massGap {G : Type} (YM : G → Type*) (spec : (g : G) → YM g → Set ℝ) : Prop :=
  ∀ g, ∃ T : YM g, 0 ∈ spec g T ∧ spec g T ⊆ Ici 0 ∧ (∃ e ∈ spec g T, 0 < e) ∧
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint (spec g T) (Ioo 0 Δ)

-- 20. Colour acts on finite-energy asymptotic particles of the continuum theory.
def qcd {Group Particle : Type} (act : Group → Particle → Particle)
    (pion nucleon : ℝ → ℂ) (lo hi : ℚ) : Prop :=
  let mass := fun (C : ℝ → ℂ) (m : ℝ) =>
    (∀ᶠ t in atTop, C t ≠ 0) ∧ Tendsto (fun t => -Real.log ‖C t‖ / t) atTop (𝓝 m)
  (∀ g x, act g x = x) ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ mass pion a ∧ mass nucleon b ∧
    b / a ∈ Icc (lo : ℝ) (hi : ℝ)

-- 18. L indexes regularized theories, T reflection-positive continuum theories.
-- Test indexes all gauge-invariant smeared observables at the chosen charged mass.
def qed {L T Test : Type} (a volume force : L → ℝ) (r : ℝ)
    (lattice : L → Test → ℂ) (continuum : T → Test → ℂ) : Prop :=
  ∃ seq : ℕ → L, ∃ t : T, ∃ g : ℝ, 0 < g ∧
    Tendsto (a ∘ seq) atTop (𝓝 0) ∧ Tendsto (volume ∘ seq) atTop atTop ∧
    (∀ i, Tendsto (fun n => lattice (seq n) i) atTop (𝓝 (continuum t i))) ∧
    Tendsto (fun n => 4 * Real.pi * r^2 * |force (seq n)|) atTop (𝓝 g)

-- 12. Use the one-electron Pauli-Fierz dynamics at the fixed nucleus, with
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

-- 16. μ is the infinite-volume spin-flip symmetric critical Gibbs law of the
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

-- 01. One pair (scalar mass, portal coupling) must fit all independently fixed data.
def scalarMatter {n : ℕ} (allowed : Set (ℝ × ℝ)) (relic cross : ℝ × ℝ → ℝ)
    (power : ℝ × ℝ → Fin n → ℝ) (abundance : Set ℝ) (bands : Fin n → Set ℝ)
    (limit : ℝ → ℝ) : Prop :=
  ∃ p ∈ allowed, relic p ∈ abundance ∧ (∀ i, power p i ∈ bands i) ∧ cross p ≤ limit p.1

-- 02. η is the ratio predicted by evolving the coupled kinetic equations.
def baryonAsymmetry {P : Type} (allowed : Set P) (η : P → ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ p ∈ allowed, η p 0 = 0 ∧ ∃ x ∈ Icc lo hi, 0 < x ∧ Tendsto (η p) atTop (𝓝 x)

-- 15. Take the late-time limit first. The two arguments of H are vacuum shift and cutoff.
def vacuumEnergy (H : ℝ → ℝ → ℝ) (response : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ 3 * h^2 ∈ Icc lo hi ∧
    ∀ shift, Tendsto (H shift) atTop (𝓝 h) ∧ response shift ≠ 0

/-! ## Quantum gravity -/

-- 06. p is the wave number magnitude. The constants must work at every regulator.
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

-- 07. Compare the finite code with energy-conserving models subject to the area cap.
-- The final isometry and entropy come from the sequential emission maps.
-- err n k is the supremum of trace distances over inputs and all k-packet subsets.
def evaporation (finalDim : ℕ → ℕ → ℕ) (maxEntropy : ℕ → ℕ → ℝ)
    (err : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ d, 2 ≤ d → (∀ᶠ n in atTop, finalDim d n = 1 ∧ maxEntropy d n = 0) ∧
    ∀ k, Tendsto (fun n => err d n k) atTop (𝓝 0)

-- 03. μ is supplied by the boundary rule. volume is evaluated on the evolved cell.
def entropyArrow {Ω : Type} (μ : ℕ → Set Ω → ℝ) (volume : ℕ → ℝ → Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧
    Tendsto (fun n => μ n {x | c * n ≤ Real.log (volume n (t n) x) -
      Real.log (volume n 0 x)}) atTop (𝓝 1)

end UnsolvedTargets
end
