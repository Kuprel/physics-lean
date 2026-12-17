import FromAxioms.EvaporationDynamics
import FromAxioms.EvaporationSpectrum

/-!
# What belongs to the measured asymptotic end

This is an explicit choice of representation. Smoothness in frequency
is unnecessary for the compactly supported packets below. Coherent
vectors over all zero-energy sectors span the output densely. The
matrix elements of the total and band energies are calibrated on that
same family. There is no common infrared cutoff on the packets.
-/

namespace FromAxioms.EvaporationRadiation
open Filter MeasureTheory EvaporationSpectrum EvaporationDynamics EvaporationReadout
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

structure Mode where
  field : Species
  degree : ℕ
  allowed : field.minimum ≤ degree
  magnetic : Fin (2 * degree + 1)

abbrev Packet := Mode → ℝ → ℂ

def Pulse (f : Packet) : Prop :=
  (Set.Finite {q | f q ≠ 0}) ∧ ∀ q,
    Continuous (f q) ∧ HasCompactSupport (f q) ∧ tsupport (f q) ⊆ Set.Ioi 0

def shifted (t : ℝ) (f : Packet) : Packet := fun q ω =>
  Complex.exp (-Complex.I * (ω * t : ℝ)) * f q ω

def spectral (a : Mode → ℝ → ℝ) (f g : Packet) :=
  ∑' q, ∫ ω in Set.Ioi (0 : ℝ), (a q ω : ℂ) * conj (f q ω) * g q ω

def bin (s : Species) (l : ℕ) (a b : ℝ) (q : Mode) (ω : ℝ) :=
  if q.field = s ∧ q.degree = l ∧ a < ω ∧ ω ≤ b then ω else 0

/-- A probe can be confined to any open positive-frequency interval
in any allowed angular mode, with fixed intensity. -/
def Resolved : Prop :=
  ∀ q : Mode, ∀ a b : ℝ, 0 ≤ a → a < b → ∃ f : Packet,
    Pulse f ∧ (∀ m, m ≠ q → f m = 0) ∧ tsupport (f q) ⊆ Set.Ioo a b ∧
    spectral (fun _ _ => 1) f f = 1

/-- Construct a compactly supported unit-intensity packet. The support
may approach zero as closely as requested. -/
theorem resolved : Resolved := by
  classical
  intro q a b ha hb
  obtain ⟨z, haz, hzb⟩ := exists_between hb
  obtain ⟨g, hg, hc, hd, hr, hz⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (Ioo_mem_nhds haz hzb)
  have hn : 0 ≤ g := fun x => (hr (Set.mem_range_self x)).1
  let I := ∫ x : ℝ, g x
  have hi : 0 < I := hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc hn (show g z ≠ 0 by rw [hz]; exact one_ne_zero)
  let f : ℝ → ℂ := fun x => (Real.sqrt (g x / I) : ℂ)
  have hs : tsupport f ⊆ tsupport g := by
    apply closure_mono
    intro x hx
    change f x ≠ 0 at hx
    change g x ≠ 0
    intro he
    exact hx (by simp [f, he])
  have hp : tsupport f ⊆ Set.Ioo a b := hs.trans hg
  let u : Packet := fun m => if m = q then f else 0
  have hq : u q = f := if_pos rfl
  have hm : ∀ m, m ≠ q → u m = 0 := fun m h => if_neg h
  refine ⟨u, ⟨(Set.finite_singleton q).subset ?_, ?_⟩, hm, hq.symm ▸ hp, ?_⟩
  · intro m h
    by_contra hne
    exact h (hm m hne)
  · intro m
    by_cases he : m = q
    · rw [he, hq]
      exact ⟨Complex.continuous_ofReal.comp (hd.continuous.div_const I).sqrt,
        hc.of_isClosed_subset (isClosed_tsupport f) hs,
        fun x hx => lt_of_le_of_lt ha (hp hx).1⟩
    · rw [hm m he]
      exact ⟨continuous_zero, HasCompactSupport.zero, by simp⟩
  · unfold spectral
    rw [tsum_eq_single q (fun m h => by simp [hm m h]), hq]
    have hp' (x : ℝ) : (1 : ℂ) * conj (f x) * f x = (g x / I : ℝ) := by
      rw [one_mul, show f x = (Real.sqrt (g x / I) : ℂ) from rfl,
        Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (hn x) hi.le)]
    simp only [Complex.ofReal_one, hp']
    rw [integral_complex_ofReal, integral_div, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact_mod_cast (div_self hi.ne')
    · intro x hx
      by_contra hne
      exact hx (lt_of_le_of_lt ha (hg (subset_tsupport g hne)).1)

variable {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace K] [CompleteSpace H]

/-- A core for an unbounded operator. This rules out assigning its
action on an untested extension of the coherent span independently. -/
def Core (A : Hamiltonian K) (P : Submodule ℂ K) : Prop :=
  P ≤ A.frequency.domain ∧ ∀ x : A.frequency.domain, ∀ ε : ℝ, 0 < ε →
    ∃ y : A.frequency.domain, y.val ∈ P ∧ ‖x.val - y.val‖ + ‖A.frequency x - A.frequency y‖ < ε

structure Port (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  vacuum : K
  coherent : K → Packet → K
  band : Species → ℕ → ℝ → ℝ → Hamiltonian K

namespace Port

variable (P : Port K) (A : Hamiltonian K)

/-- This includes every degeneracy of the zero-energy space, with no
trace over a possible memory label. -/
def span : Submodule ℂ K :=
  Submodule.span ℂ {x | ∃ v f, A.Acts v 0 ∧ Pulse f ∧ x = P.coherent v f}

def Calibrates (B : Hamiltonian K) (a : Mode → ℝ → ℝ) : Prop :=
  Core B (P.span A) ∧ ∀ v w, A.Acts v 0 → A.Acts w 0 → ∀ f g, Pulse f → Pulse g →
    ∃ y, B.Acts (P.coherent w g) y ∧
      ⟪P.coherent v f, y⟫_ℂ =
        ⟪P.coherent v f, P.coherent w g⟫_ℂ * spectral a f g

/-- The matrix elements use unnormalized exponential vectors. The
vacuum at the start of collapse is fixed once and for all. -/
structure Complete : Prop where
  normalized : ‖P.vacuum‖ = 1
  empty : A.Acts P.vacuum 0
  base : ∀ v, A.Acts v 0 → P.coherent v 0 = v
  gram : ∀ v w, A.Acts v 0 → A.Acts w 0 → ∀ f g, Pulse f → Pulse g →
    ⟪P.coherent v f, P.coherent w g⟫_ℂ =
      ⟪v,w⟫_ℂ * Complex.exp (spectral (fun _ _ => 1) f g)
  translate : ∀ v, A.Acts v 0 → ∀ f, Pulse f → ∀ t, Pulse (shifted t f) ∧
    A.flow.U t (P.coherent v f) = P.coherent v (shifted t f)
  dense : (P.span A).topologicalClosure = ⊤
  energy : P.Calibrates A A (fun _ ω => ω)
  invariant : ∀ s l a b, 0 ≤ a → a < b → ∀ t x y, (P.band s l a b).Acts x y →
    (P.band s l a b).Acts (A.flow.U t x) (A.flow.U t y)
  spectrometer : ∀ s l a b, 0 ≤ a → a < b →
    P.Calibrates A (P.band s l a b) (bin s l a b)

theorem vacuum_fixed (h : P.Complete A) (t : ℝ) : A.flow.U t P.vacuum = P.vacuum := by
  have hz : Pulse 0 := ⟨by simp, fun _ => ⟨continuous_zero, HasCompactSupport.zero, by simp⟩⟩
  have he : shifted t 0 = 0 := by ext; simp [shifted]
  simpa only [h.base _ h.empty, he] using (h.translate _ h.empty 0 hz t).2

theorem band_energy (h : P.Complete A) {s : Species} {l : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (t ℏ : ℝ) {x : K} (hx : x ∈ (P.band s l a b).frequency.domain) :
    (P.band s l a b).energy ℏ (A.flow.U t x) = (P.band s l a b).energy ℏ x := by
  have he : (P.band s l a b).Acts x ((P.band s l a b).frequency ⟨x,hx⟩) := ⟨hx,rfl⟩
  rw [(P.band s l a b).energy_eq ℏ (h.invariant s l a b ha hab t _ _ he),
    (P.band s l a b).energy_eq ℏ he, LinearIsometryEquiv.inner_map_map]

/-- No positive infrared threshold can exhaust the required probes. -/
theorem soft (h : P.Complete A) (q : Mode) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : Packet, Pulse f ∧ tsupport (f q) ⊆ Set.Ioo 0 δ ∧
      ⟪P.coherent P.vacuum f, P.coherent P.vacuum f⟫_ℂ = Complex.exp 1 := by
  obtain ⟨f, hf, _, hs, he⟩ := resolved q 0 δ le_rfl hd
  refine ⟨f, hf, hs, ?_⟩
  rw [h.gram _ _ h.empty h.empty f f hf hf, he, inner_self_eq_norm_sq_to_K, h.normalized,
    RCLike.ofReal_one, one_pow, one_mul]

end Port

variable {J : ℕ → Type} [∀ n, Fintype (J n)] (D : Theory H K J)

/-- At the reference time only the designated new preparations must
have an empty output. A time translate of such a state can already
have radiated. The test is pointwise in the continuum limit. -/
def InitiallyEmpty (P : Port K) (C : Submodule ℂ H) : Prop :=
  ∀ ψ ∈ C, Tendsto (fun n => D.outgoingReading n 0 ψ
    (InnerProductSpace.rankOne ℂ P.vacuum P.vacuum)) atTop (𝓝 ((‖ψ‖ : ℂ) ^ 2))

def finiteEnergy (B : Hamiltonian K) (ψ : H) (t : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ j, D.history n t ψ j ∈ B.frequency.domain

def energyAt (B : Hamiltonian K) (ℏ : ℝ) (ψ : H) (t : ℝ) (n : ℕ) :=
  ∑ j, B.energy ℏ (D.history n t ψ j)

def emitted (B : Hamiltonian K) (ℏ : ℝ) (ψ : H) (t : ℝ) :=
  (atTop : Filter ℕ).limUnder (energyAt D B ℏ ψ t)

/-- Only use the energy readout when all conditional vectors are in the
operator domain on a tail and the finite-time energy has a limit. -/
def MeasurableEnergy (B : Hamiltonian K) (ℏ : ℝ) (ψ : H) (t : ℝ) : Prop :=
  finiteEnergy D B ψ t ∧ Cauchy (map (energyAt D B ℏ ψ t) atTop)

theorem read_energy {B : Hamiltonian K} {ℏ : ℝ} {ψ : H} {t : ℝ}
    (h : MeasurableEnergy D B ℏ ψ t) :
    Tendsto (energyAt D B ℏ ψ t) atTop (𝓝 (emitted D B ℏ ψ t)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp h.2)

end
end FromAxioms.EvaporationRadiation

/-!
## Accounting for every measured frequency and angular band

At finite time the total radiated energy and all its bands are read from
the same microscopic trajectory. A density is a witness for derivatives
of these readouts on *every* frequency interval. The independent energy
readout must see no extra power beyond the limit of the band sums.
-/

namespace FromAxioms.EvaporationBands
open Filter MeasureTheory Set EvaporationSpectrum EvaporationDynamics
open EvaporationRadiation EvaporationPower
open scoped Topology
noncomputable section

variable {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace K] [CompleteSpace H]
    {J : ℕ → Type} [∀ n, Fintype (J n)]
    (D : Theory H K J) (P : Port K) (ℏ : ℝ) (ψ : H)

def ObservedAt (t : ℝ) : Prop :=
  MeasurableEnergy D D.outgoing ℏ ψ t ∧ ∀ s l a b, 0 ≤ a → a < b →
    MeasurableEnergy D (P.band s l a b) ℏ ψ t

def partialPower (t : ℝ) (l : ℕ) (w : ℝ) :=
  ∑ s, deriv (emitted D (P.band s l 0 w) ℏ ψ) t

/-- First differentiate the emitted band energy with respect to time,
then differentiate with respect to the upper frequency. Only the values
at positive frequencies with the regularity proved below are used. -/
def occupation (t : ℝ) : Spectrum := fun s l ω =>
  deriv (fun w => deriv (emitted D (P.band s l 0 w) ℏ ψ) t) ω *
    (2 * Real.pi) / ((2 * (l : ℝ) + 1) * ℏ * ω)

/-- N is the mean occupation per magnetic index. The band Hamiltonian
collects all 2l+1 magnetic indices for this species. -/
structure ResolvedFlux (t : ℝ) (N : Spectrum) : Prop where
  excluded : ∀ (s : Species) (l : ℕ), l < s.minimum → ∀ ω > 0, N s l ω = 0
  regular : ∀ s l, ContinuousOn (N s l) (Ioi 0)
  positive : ∀ s l ω, 0 < ω → 0 ≤ N s l ω
  finite : ∀ s l, IntegrableOn (ScalarLuminosity.energy ℏ (N s) l) (Ioi 0)
  density : ∀ s l a b, 0 ≤ a → a < b →
    HasDerivAt (emitted D (P.band s l a b) ℏ ψ)
      ((2 * (l : ℝ) + 1) * (∫ ω in a..b, ScalarLuminosity.energy ℏ (N s) l ω) /
        (2 * Real.pi)) t
  total : DifferentiableAt ℝ (emitted D D.outgoing ℏ ψ) t
  no_escape : ∃ q : ℕ → ℝ, (∀ L : ℕ,
    Tendsto (fun w => ∑ l ∈ Finset.range L, partialPower D P ℏ ψ t l w) atTop (𝓝 (q L))) ∧
    Tendsto q atTop (𝓝 (deriv (emitted D D.outgoing ℏ ψ) t))

namespace ResolvedFlux
variable {D P ℏ ψ} {t : ℝ} {N : Spectrum} (h : ResolvedFlux D P ℏ ψ t N)

private theorem aggregate (ℏ : ℝ) (N : Spectrum) (l : ℕ) :
    ScalarLuminosity.energy ℏ (counts N) l =
      fun ω => ∑ s, ScalarLuminosity.energy ℏ (N s) l ω := by
  funext ω
  simp only [ScalarLuminosity.energy, counts, Finset.mul_sum]

include h

theorem reconstruct (hh : 0 < ℏ) (s : Species) (l : ℕ) {ω : ℝ} (hw : 0 < ω) :
    occupation D P ℏ ψ t s l ω = N s l ω := by
  let E := ScalarLuminosity.energy ℏ (N s) l
  have hc : ContinuousOn E (Ioi 0) :=
    (continuousOn_const.mul continuousOn_id).mul (h.regular s l)
  have hi : IntervalIntegrable E volume 0 ω :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mpr
      ((h.finite s l).mono_set fun _ hx => hx.1)
  have ht := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi ω hw) (hc.continuousAt (Ioi_mem_nhds hw))
  have hd : HasDerivAt (fun w => deriv (emitted D (P.band s l 0 w) ℏ ψ) t)
      ((2 * (l : ℝ) + 1) * E ω / (2 * Real.pi)) ω := by
    apply ((ht.const_mul _).div_const _).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hw] with w hw'
    exact (h.density s l 0 w le_rfl hw').deriv
  have hl : 0 < 2 * (l : ℝ) + 1 := by positivity
  unfold occupation
  rw [hd.deriv]
  unfold E ScalarLuminosity.energy
  field_simp

theorem unique {M : Spectrum} (g : ResolvedFlux D P ℏ ψ t M)
    (hh : 0 < ℏ) (s : Species) (l : ℕ) {ω : ℝ} (hw : 0 < ω) : N s l ω = M s l ω :=
  (h.reconstruct hh s l hw).symm.trans (g.reconstruct hh s l hw)

theorem integrable (l : ℕ) : IntegrableOn (ScalarLuminosity.energy ℏ (counts N) l) (Ioi 0) := by
  rw [aggregate]
  exact integrable_finsetSum Finset.univ fun s _ => h.finite s l

theorem partial_eq (l : ℕ) {w : ℝ} (hw : 0 < w) :
    partialPower D P ℏ ψ t l w =
      (2 * (l : ℝ) + 1) * (∫ ω in (0 : ℝ)..w, ScalarLuminosity.energy ℏ (counts N) l ω) /
        (2 * Real.pi) := by
  have hi (s : Species) : IntervalIntegrable (ScalarLuminosity.energy ℏ (N s) l) volume 0 w :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mpr
      ((h.finite s l).mono_set (fun _ hx => hx.1))
  simp only [partialPower, (h.density _ l 0 w le_rfl hw).deriv, aggregate,
    intervalIntegral.integral_finsetSum (fun s _ => hi s), Finset.mul_sum, Finset.sum_div]

theorem bandwidth (l : ℕ) :
    Tendsto (partialPower D P ℏ ψ t l) atTop
      (𝓝 (ScalarLuminosity.power ℏ (counts N) l)) := by
  have ht := intervalIntegral_tendsto_integral_Ioi 0 (h.integrable l)
    (tendsto_id (x := (atTop : Filter ℝ)))
  refine ((ht.const_mul (2 * (l : ℝ) + 1)).div_const (2 * Real.pi)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  exact (h.partial_eq l hw).symm

/-- The independent full-energy derivative and the packet-frequency
calculation therefore give the same power. -/
theorem exhaustive : Exhausts N ℏ (deriv (emitted D D.outgoing ℏ ψ) t) := by
  obtain ⟨q, hq, ht⟩ := h.no_escape
  refine ⟨h.integrable, 1, one_pos, 1, one_pos, q, fun L => ?_, ht⟩
  have he : (∑ l ∈ Finset.range L, ScalarLuminosity.power ℏ (counts N) l) = q L :=
    tendsto_nhds_unique (tendsto_finsetSum _ (fun l _ => h.bandwidth l)) (hq L)
  rw [← he]
  exact tendsto_finsetSum _ fun l _ => ScalarLuminosity.frequency_sum one_pos one_pos l
    (h.integrable l)

end ResolvedFlux
end
end FromAxioms.EvaporationBands

/-!
## Connecting the measured band energies to the scattering problem

The outgoing counter acts on K alone. Pull it back through the actual
evolution and compare the resulting vector on each prepared state with
the two creation amplitudes from the reference cut. The error concerns
vectors in the same microscopic space, before forming an occupation.
-/

namespace FromAxioms.EvaporationMatching
open Filter EvaporationSpectrum EvaporationPower EvaporationPackets
open EvaporationDynamics EvaporationReadout EvaporationRadiation EvaporationBands
open scoped Topology InnerProductSpace
noncomputable section

structure Counters (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : ℕ → Type) [∀ n, Fintype (J n)] where
  outgoing : ℕ → Mode → ℝ → ℝ → K →L[ℂ] K
  incoming : ∀ n, Mode → ℝ → ℝ → ℝ → Bool → Total K (J n) →L[ℂ] Total K (J n)
  resolving : ℕ → ℝ
  late : Tendsto resolving atTop atTop

variable {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace K] [CompleteSpace H]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

namespace Counters
variable (O : Counters K J) (D : Theory H K J) (ψ : H)

/-- In the Heisenberg picture the count is the norm squared of this
vector, with no access to the hidden label i. -/
def response (q : Mode) (u ω : ℝ) (n : ℕ) : Total K (J n) :=
  (D.total n).flow.U (-u)
    (WithLp.toLp 2 fun i => O.outgoing n q u ω (D.history n u ψ i))

theorem inclusive (q : Mode) (u ω : ℝ) (n : ℕ) :
    ‖O.response D ψ q u ω n‖ ^ 2 =
      ∑ i, ‖O.outgoing n q u ω (D.history n u ψ i)‖ ^ 2 := by
  rw [response, LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]

def measured (u : ℝ) (q : Mode) (ω : ℝ) :=
  (atTop : Filter ℕ).limUnder fun n => ‖O.response D ψ q u ω n‖ ^ 2

/-- All magnetic indices are checked against the independent
spectrometer. The comparison experiment uses the same detector and
incoming-mode definitions on every state. -/
def Scattering (u r ε : ℝ) (B : Bath) (error size N : Spectrum) : Prop :=
  ∀ q : Mode, ∀ ω : ℝ, 0 < ω → ∀ hx : 0 < r * ω,
    let w := B.wave q.field q.degree (r * ω) ⟨q.allowed, hx⟩
    let p := fun n => D.prepare n ψ
    let A := fun n => O.incoming n q u r ω
    Vacuum p A ∧
    Tendsto (fun n => ‖O.response D ψ q u ω n‖ ^ 2) atTop (𝓝 (N q.field q.degree ω)) ∧
    Close (O.response D ψ q u ω) (pulled p A w O.resolving) ε
      (error q.field q.degree (r * ω)) (size q.field q.degree (r * ω))

variable {O D ψ} {u r ε κ : ℝ} {B : Bath} {error size N : Spectrum}

theorem Scattering.observed (h : O.Scattering D ψ u r ε B error size N)
    (hr : 0 < r) (q : Mode) {ω : ℝ} (hw : 0 < ω) :
    O.measured D ψ u q ω = N q.field q.degree ω :=
  (h q ω hw (mul_pos hr hw)).2.1.limUnder_eq

theorem Scattering.matches (h : O.Scattering D ψ u r ε B error size N)
    (hr : 0 < r) (he : 0 ≤ ε) (ha : Envelope (error * size) κ)
    {P : Port K} {ℏ : ℝ} (hf : ResolvedFlux D P ℏ ψ u N) :
    Matches B (error * size) N r ε := by
  intro s l ω hw
  have hx := mul_pos hr hw
  by_cases hl : s.minimum ≤ l
  · let q : Mode := ⟨s,l,hl,⟨0, by omega⟩⟩
    obtain ⟨hv,ht,hc⟩ := h q ω hw hx
    have hs := creation_limit (B.wave s l (r * ω) ⟨hl,hx⟩) hv hx O.late
    rw [B.stationary_eq, Bath.Γ, dif_pos (And.intro hl hx)]
    exact hc.counts ht hs
  · have hz : ¬ (s.minimum ≤ l ∧ 0 < r * ω) := fun hh => hl hh.1
    rw [hf.excluded s l (lt_of_not_ge hl) ω hw, Bath.stationary, dif_neg hz,
      sub_zero, abs_zero]
    exact mul_nonneg he (ha.positive s l _ hx)

end Counters
end
end FromAxioms.EvaporationMatching
