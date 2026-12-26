import math.EvaporationRadiation
import math.EvaporationDynamics
import math.EvaporationIncoming

/-!
# One microscopic experiment throughout the collapse

The apparatus, asymptotic sectors and theory are fixed independently
of either prospective verdict. A family of mass ranges approaches the
macroscopic limit. Tests must work on all normalized superpositions in
each range. The endpoint question is posed on the closed span of all
their time translates, including superpositions across different ranges.
-/

namespace Theory.EvaporationCollapse
open Filter EvaporationSpectrum EvaporationDynamics EvaporationReadout
open EvaporationGeometry EvaporationRadiation EvaporationField EvaporationPower
open EvaporationBands EvaporationRecords EvaporationMatching EvaporationIncoming
open scoped Topology InnerProductSpace
noncomputable section

structure Family (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  shell : ℕ → Submodule ℂ H
  tolerance : ℕ → ℝ
  fraction : ℝ

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

/-- States prepared at the reference time. This subspace need not
be invariant under the free time translations. -/
abbrev Family.preparations (F : Family H) : Submodule ℂ H :=
  (⨆ k, F.shell k).topologicalClosure

structure Trial (F : Family H) where
  k : ℕ
  ψ : H
  inside : ψ ∈ F.shell k
  unit : ‖ψ‖ = 1

/-- Electric charge and three angular momentum components on the
prepared sector. The generators on the total space may be unbounded.
The names are not tested. The conditions below only ask that the four
operators vanish on every history, as the zero operator does. -/
structure Charges (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : ℕ → Type) [∀ n, Fintype (J n)] where
  op : ∀ n, Option (Fin 3) → Total K (J n) →ₗ.[ℂ] Total K (J n)
  real : ∀ n j, IsSelfAdjoint (op n j)

/-- The instrument reports the presence of a localized residual object
and the total energy left outside the outgoing radiation factor.
A record can have zero energy and still be detected. -/
structure Inventory (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : ℕ → Type) [∀ n, Fintype (J n)] where
  localized : ∀ n, Total K (J n) →L[ℂ] Total K (J n)
  residual : ∀ n, Total K (J n) →L[ℂ] Total K (J n)

structure Setup (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    (J : ℕ → Type) [∀ n, Fintype (J n)] where
  c : Constants
  D : Theory H K J
  injection : Injection H K J
  F : Family H
  P : Port K
  O : Probes K J
  counters : Counters K J
  charges : Charges K J
  inventory : Inventory K J

namespace Setup
variable (S : Setup H K J)

def mass (ψ : H) := S.D.incoming.energy S.c.hbar ψ

def energy (ψ : H) := emitted S.D S.D.outgoing S.c.hbar ψ

def spectrum (ψ : H) := occupation S.D S.P S.c.hbar ψ

/-- The labels are part of the specification of the finite-cutoff
instrument, before any state or endpoint limit is chosen. -/
def Calibrated : Prop := by
  classical
  exact ∀ n, ∀ x : Total K (J n),
    S.inventory.localized n x none = 0 ∧ S.inventory.residual n x none = 0 ∧
    ∀ j, S.inventory.localized n x (some j) =
      (if j ∈ (S.D.detector n).localized then x (some j) else 0) ∧
      S.inventory.residual n x (some j) = ((S.D.detector n).cost j : ℂ) • x (some j)

def Neutral : Prop :=
  ∀ n j ψ t, ∃ h : S.D.history n t ψ ∈ (S.charges.op n j).domain,
    S.charges.op n j ⟨S.D.history n t ψ, h⟩ = 0

/-- The regulated preparations have the correct initial mean energy.
We do not require the prepared states to be exact energy eigenvectors. -/
def Prepared (ψ : H) : Prop :=
  ψ ∈ S.D.incoming.frequency.domain ∧
  (∀ᶠ n in atTop, S.D.prepare n ψ ∈ (S.D.total n).frequency.domain) ∧
  Tendsto (fun n => (S.D.total n).energy S.c.hbar (S.D.prepare n ψ)) atTop (𝓝 (S.mass ψ))

/-- Energy seen by the detectors. Its comparison with the conserved
microscopic Hamiltonian includes the full, potentially unbounded,
outgoing generator. Test arbitrary superpositions in the domain. -/
def measuredEnergy (ψ : H) (z : EvaporationOrder.Sample) :=
  (S.D.emission z).residual ψ + energyAt S.D S.D.outgoing S.c.hbar ψ z.2 z.1

def EnergyBalance (ψ : H) (t : ℝ) : Prop :=
  MeasurableEnergy S.D S.D.outgoing S.c.hbar ψ t ∧
  Tendsto (fun n => S.measuredEnergy ψ (n,t) -
    (S.D.total n).energy S.c.hbar (S.D.history n t ψ)) atTop (𝓝 0)

structure Admissible : Prop where
  error : ∀ k, 0 < S.F.tolerance k ∧ S.F.tolerance k < 1
  accuracy : Tendsto S.F.tolerance atTop (𝓝 0)
  duration : 0 < S.F.fraction
  dense : (Submodule.span ℂ {x | ∃ (t : ℝ) (v : Trial S.F),
    x = S.D.incoming.flow.U t v.ψ}).topologicalClosure = ⊤
  pairs : ∀ k, ∃ v w : Trial S.F, v.k = k ∧ w.k = k ∧
    ⟪v.ψ, w.ψ⟫_ℂ = 0 ∧ S.mass v.ψ = S.mass w.ψ
  positive : ∀ v : Trial S.F, 0 < S.mass v.ψ
  large : ∀ v : Trial S.F, S.c.planck ≤ S.F.tolerance v.k * S.mass v.ψ
  domain : ∀ v : Trial S.F, v.ψ ∈ S.D.incoming.frequency.domain
  prepare : ∀ ψ ∈ S.D.incoming.frequency.domain, S.Prepared ψ
  balance : ∀ ψ ∈ S.D.incoming.frequency.domain, ∀ t ≥ 0, S.EnergyBalance ψ t
  past : Incoming S.D S.injection S.D.prepare
  neutral : S.Neutral
  records : S.Calibrated
  empty : InitiallyEmpty S.D S.P S.F.preparations
  radiation : S.P.Complete S.D.outgoing
  covariance : S.O.Covariant S.D

variable {S}

theorem Admissible.prepared (h : S.Admissible) (v : Trial S.F) : S.Prepared v.ψ :=
  h.prepare _ (h.domain v)

theorem Admissible.total_energy (h : S.Admissible) {ψ : H}
    (hd : ψ ∈ S.D.incoming.frequency.domain) (t : ℝ) :
    Tendsto (fun n => (S.D.total n).energy S.c.hbar (S.D.history n t ψ))
      atTop (𝓝 (S.mass ψ)) := by
  obtain ⟨_,he,ht⟩ := h.prepare ψ hd
  refine ht.congr' (he.mono fun n hn => ?_)
  exact ((S.D.total n).invariant _ t hn).symm

theorem Admissible.detectors (h : S.Admissible) {ψ : H}
    (hd : ψ ∈ S.D.incoming.frequency.domain) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => S.measuredEnergy ψ (n,t)) atTop (𝓝 (S.mass ψ)) := by
  simpa only [sub_add_cancel, zero_add] using
    ((h.balance ψ hd t ht).2.add (h.total_energy hd t))

theorem Admissible.nontrivial (h : S.Admissible) : Nontrivial H := by
  obtain ⟨v, _⟩ := h.pairs 0
  exact ⟨v.ψ, 0, fun hz => by simpa [hz] using v.unit⟩

theorem Admissible.arbitrarily_large (h : S.Admissible) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ k in atTop, ∀ v : Trial S.F, v.k = k → C * S.c.planck < S.mass v.ψ := by
  have ht := h.accuracy.const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with k hk
  intro v hv
  have hb := mul_le_mul_of_nonneg_left (h.large v) hc.le
  rw [← mul_assoc, hv] at hb
  exact hb.trans_lt ((mul_lt_mul_of_pos_right hk (h.positive v)).trans_eq (one_mul _))

theorem Admissible.unbounded_on (h : S.Admissible) (R : ℝ) :
    ∃ x : S.D.incoming.frequency.domain, x.val ∈ S.F.preparations ∧
      ‖x.val‖ = 1 ∧ R < ‖S.D.incoming.frequency x‖ := by
  let A := S.D.incoming
  let C := (|S.c.hbar * R| + 1) / S.c.planck
  have hp := S.c.planck_pos
  have hc : 0 < C := div_pos (by positivity) hp
  obtain ⟨k,hk⟩ := (h.arbitrarily_large C hc).exists
  obtain ⟨v,w,hv,_⟩ := h.pairs k
  have hg := hk v hv
  unfold C at hg
  rw [div_mul_cancel₀ _ hp.ne'] at hg
  have hm : S.c.hbar * R < S.mass v.ψ :=
    lt_trans ((le_abs_self _).trans_lt (lt_add_one _)) hg
  let x : A.frequency.domain := ⟨v.ψ,(h.prepared v).1⟩
  have he : A.Acts v.ψ (A.frequency x) := ⟨x.property,rfl⟩
  change S.c.hbar * R < A.energy S.c.hbar v.ψ at hm
  rw [A.energy_eq _ he] at hm
  have hx : v.ψ ∈ S.F.preparations :=
    Submodule.le_topologicalClosure _ ((le_iSup S.F.shell v.k) v.inside)
  refine ⟨x,hx,v.unit,(lt_of_mul_lt_mul_left hm S.c.quantum.le).trans_le ?_⟩
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
    (by rw [v.unit,one_mul]))

theorem Admissible.unbounded (h : S.Admissible) (R : ℝ) :
    ∃ x : S.D.incoming.frequency.domain, ‖x.val‖ = 1 ∧ R < ‖S.D.incoming.frequency x‖ := by
  obtain ⟨x,_,hx,hr⟩ := h.unbounded_on R
  exact ⟨x,hx,hr⟩

theorem Admissible.preparations_infinite (h : S.Admissible) :
    ¬ FiniteDimensional ℂ S.F.preparations := by
  intro hf
  let A := S.D.incoming.frequency
  let R := A.domain ⊓ S.F.preparations
  let B := LinearMap.toContinuousLinearMap
    (A.toFun.comp (Submodule.inclusion (show R ≤ A.domain from inf_le_left)))
  obtain ⟨x,hm,hx,hr⟩ := h.unbounded_on ‖B‖
  let u : R := ⟨x.val,x.property,hm⟩
  have he : ‖u‖ = 1 := hx
  have hb := B.le_opNorm u
  rw [he, mul_one] at hb
  exact hr.not_ge hb

theorem Admissible.infinite (h : S.Admissible) : ¬ FiniteDimensional ℂ H := by
  intro hf
  exact h.preparations_infinite (by infer_instance)

private theorem vacuum_bound (h : S.Admissible) {m : ℕ} {v : Fin m → H}
    (hv : Orthonormal ℂ v) (n : ℕ) :
    (∑ i, (S.D.outgoingReading n 0 (v i)
      (InnerProductSpace.rankOne ℂ S.P.vacuum S.P.vacuum)).re) ≤
        (Fintype.card (J n) : ℝ) + 1 := by
  classical
  let T := S.D.emission (n,0)
  have he (i : Fin m) :
      (S.D.outgoingReading n 0 (v i)
        (InnerProductSpace.rankOne ℂ S.P.vacuum S.P.vacuum)).re =
      ∑ j, ‖⟪S.P.vacuum,S.D.prepare n (v i) j⟫_ℂ‖ ^ 2 := by
    rw [S.D.outgoing_rank_one]
    change (T.radiation (v i) (v i) S.P.vacuum S.P.vacuum).re = _
    rw [← T.gram, show (⟪T.slice (v i) S.P.vacuum,T.slice (v i) S.P.vacuum⟫_ℂ).re =
      ‖T.slice (v i) S.P.vacuum‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
      EuclideanSpace.norm_sq_eq]
    simp only [EvaporationRecords.Emission.slice_apply, T, Theory.emission,
      EvaporationReadout.op, neg_zero, S.D.outgoing.flow.zero, S.D.initial]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hb (j : Option (J n)) :
      (∑ i, ‖⟪S.P.vacuum,S.D.prepare n (v i) j⟫_ℂ‖ ^ 2) ≤ 1 := by
    let u : Total K (J n) := PiLp.single 2 j S.P.vacuum
    have hi (i : Fin m) : ⟪S.D.prepare n (v i),u⟫_ℂ =
        ⟪S.D.prepare n (v i) j,S.P.vacuum⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp [u]
      · intro k _ hk
        simp [u,hk]
      · simp
    have hs := (hv.comp_linearIsometry (S.D.prepare n)).sum_inner_products_le
      (s := Finset.univ) u
    have hu : ‖u‖ = 1 := by simp [u,h.radiation.normalized]
    simpa only [Function.comp_apply, hi, hu, one_pow, norm_inner_symm _ S.P.vacuum] using hs
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j).trans_eq ?_
  simp

/-- The vacuum initialization condition and the full mass family force
the number of available hidden labels to grow without bound. -/
theorem Admissible.records_grow (h : S.Admissible) :
    Tendsto (fun n => Fintype.card (J n)) atTop atTop := by
  classical
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ S.F.preparations
  have : Infinite ι := not_finite_iff_infinite.mp fun hf => by
    let _ := Fintype.ofFinite ι
    exact h.preparations_infinite b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  refine tendsto_atTop.2 fun m => ?_
  let j : Fin (m+1) → ι := fun i => Infinite.natEmbedding ι i.val
  let v := S.F.preparations.subtypeₗᵢ ∘ (b ∘ j)
  have hv : Orthonormal ℂ v :=
    (b.orthonormal.comp j fun _ _ he =>
      Fin.ext ((Infinite.natEmbedding ι).injective he)).comp_linearIsometry _
  let f := fun n i => (S.D.outgoingReading n 0 (v i)
    (InnerProductSpace.rankOne ℂ S.P.vacuum S.P.vacuum)).re
  have he (i : Fin (m+1)) : Tendsto (fun n => f n i) atTop (𝓝 1) := by
    have ht := (Complex.continuous_re.tendsto _).comp (h.empty (v i) (b (j i)).property)
    simpa only [Function.comp_def, hv.1 i, Complex.ofReal_one, one_pow, Complex.one_re, f] using ht
  have hs : Tendsto (fun n => ∑ i, f n i) atTop (𝓝 ((m : ℝ) + 1)) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => he i)
  filter_upwards [hs.eventually_const_lt (lt_add_one _)] with n hn
  have hc : (m : ℝ) < Fintype.card (J n) + (1 : ℝ) := hn.trans_le (vacuum_bound h hv n)
  have hn' : m < Fintype.card (J n) + 1 := by exact_mod_cast hc
  exact Nat.le_of_lt_succ hn'

theorem Calibrated.local_probability (h : S.Calibrated) (n : ℕ) (t : ℝ) (ψ : H) :
    ‖S.inventory.localized n (S.D.history n t ψ)‖ ^ 2 =
      (S.D.emission (n,t)).remnant ψ := by
  classical
  let x := S.D.history n t ψ
  change ‖S.inventory.localized n x‖ ^ 2 = (read (S.D.detector n) (S.D.history n t)
    (S.D.outgoing.flow.U (-t))).remnant ψ
  rw [EvaporationReadout.remnant, PiLp.norm_sq_eq_of_L2, Fintype.sum_option, (h n x).1]
  rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  symm
  refine (Finset.sum_congr rfl (g := fun j => ‖S.inventory.localized n x (some j)‖ ^ 2)
    (fun j hj => ?_)).trans (Finset.sum_subset (Finset.subset_univ _) ?_)
  · rw [((h n x).2.2 j).1, ite_eq_left hj]
  · intro j _ hj
    rw [((h n x).2.2 j).1, ite_eq_right hj, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]

theorem Calibrated.residual_energy (h : S.Calibrated) (n : ℕ) (t : ℝ) (ψ : H) :
    S.D.reading n t ψ (S.inventory.residual n) = ((S.D.emission (n,t)).residual ψ : ℂ) := by
  let x := S.D.history n t ψ
  change ⟪x, S.inventory.residual n x⟫_ℂ =
    ((read (S.D.detector n) (S.D.history n t) (S.D.outgoing.flow.U (-t))).residual ψ : ℂ)
  rw [EvaporationReadout.residual, PiLp.inner_apply, Fintype.sum_option, (h n x).2.1,
    inner_zero_right, zero_add, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [((h n x).2.2 j).2, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul,
    Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]

end Setup

/-- Geometry and detector data for one trial. The bounds on the
validity interval are proved separately. -/
structure Scene where
  chart : Chart
  stress : Tensor
  green : Propagator chart
  mean : Field
  mass : ℝ → ℝ
  start : ℝ
  stop : ℝ

/-- Auxiliary evidence to be constructed from a given experiment.
It contains no channel, limit kernel, remnant probability or verdict. -/
structure Comparison (S : Setup H K J) where
  bath : Bath
  κ : ℝ
  error : Spectrum
  size : Spectrum
  scene : Trial S.F → Scene

namespace Comparison
variable {S : Setup H K J} (C : Comparison S)

def envelope : Spectrum := C.error * C.size

def Location (v : Trial S.F) : Prop :=
  let X := C.scene v
  X.chart.Spherical ∧ X.chart.AsymptoticallyFlat ∧
  (∀ y, event 0 y ∈ X.chart.regular) ∧
  (∀ t < 0, ∀ r, ¬ X.chart.Trapped t r) ∧
  Incident X.stress (S.mass v.ψ) ∧
  X.chart.Forms S.c.G (S.mass v.ψ) X.start ∧
  Chart.Isolated X.stress 0 ∧
  (∀ u ≥ 0, X.chart.Bondi S.c.G u (X.mass u) ∧ 0 ≤ X.mass u) ∧
  ∀ u ∈ Set.Icc X.start X.stop, X.chart.StaticError S.c.G u (X.mass u) (S.F.tolerance v.k)

def Correspondence (v : Trial S.F) : Prop :=
  let X := C.scene v
  let L := S.c.hbar * S.c.G
  let ε := S.F.tolerance v.k
  S.O.Reads S.D X.chart v.ψ X.stress ∧
    S.O.Scalar S.D S.c.hbar L ε (S.c.G * S.mass v.ψ) X.chart X.green v.ψ X.mean ∧
    S.O.Coupled S.D S.c.hbar L ε (S.c.G * S.mass v.ψ) X.chart X.green v.ψ X.mean X.stress ∧
    Einstein S.c.G S.c.hbar (S.mass v.ψ) ε X.chart X.stress

/-- Bondi mass, the escaping energy and the residual register have
independent operational definitions. Matching them is a physical task
at each finite time, including times beyond the slow interval. -/
def Accounting (v : Trial S.F) : Prop :=
  let X := C.scene v
  S.energy v.ψ 0 = 0 ∧ ∀ u ≥ 0,
    ObservedAt S.D S.P S.c.hbar v.ψ u ∧
    X.mass u + S.energy v.ψ u = S.mass v.ψ

def Radiates (v : Trial S.F) : Prop :=
  let X := C.scene v
  let ε := S.F.tolerance v.k
  0 ≤ X.start ∧ X.start < X.stop ∧
  S.F.fraction * (S.c.G ^ 2 * S.mass v.ψ ^ 3 / S.c.hbar) ≤ X.stop - X.start ∧
  ContinuousOn X.mass (Set.Icc X.start X.stop) ∧
  (∀ u ∈ Set.Icc X.start X.stop, S.c.planck ≤ ε * X.mass u) ∧
  ∀ u ∈ Set.Ioo X.start X.stop,
    ResolvedFlux S.D S.P S.c.hbar v.ψ u (S.spectrum v.ψ u) ∧
    S.counters.Scattering S.D v.ψ u (S.c.G * X.mass u) ε C.bath C.error C.size (S.spectrum v.ψ u) ∧
    ∀ d, Tendsto (fun r => 4 * Real.pi * r ^ 2 * (X.stress 0 0).val (Chart.outgoing u r d))
      atTop (𝓝 (deriv (S.energy v.ψ) u))

/-- No infinite-time extrapolation occurs in these tests. -/
structure Physical : Prop where
  setup : S.Admissible
  greybody : FinitePower C.bath C.κ
  integrable_error : Envelope C.envelope C.κ
  collapse : ∀ v, C.Location v
  fields : ∀ v, C.Correspondence v
  ledger : ∀ v, C.Accounting v
  slow : ∀ v, C.Radiates v

/-- The residual register reads the same mass as the far-zone
metric. This equality follows from the two independent balances. -/
theorem Physical.residual_limit {C : Comparison S} (h : C.Physical)
    (v : Trial S.F) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (S.D.emission (n,t)).residual v.ψ)
      atTop (𝓝 ((C.scene v).mass t)) := by
  obtain ⟨ho,he⟩ := (h.ledger v).2 t ht
  have hf := (h.setup.detectors (h.setup.domain v) ht).sub (read_energy S.D ho.1)
  rw [← he] at hf
  simpa only [Setup.measuredEnergy, Setup.energy, add_sub_cancel_right] using hf

end Comparison
end
end Theory.EvaporationCollapse

/-!
## Consequences in the macroscopic regime

All statements concern times strictly inside the calibrated slow
interval, except for the bound comparing its endpoints. In particular
none supplies an equation of motion at Planck mass.
-/

namespace Theory.EvaporationCollapse.Comparison
open Filter EvaporationSpectrum EvaporationPower EvaporationBands
open scoped Topology
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {S : Setup H K J} {C : Comparison S}

def During (C : Comparison S) (v : Trial S.F) (u : ℝ) :=
  u ∈ Set.Ioo (C.scene v).start (C.scene v).stop

def refPower (C : Comparison S) (v : Trial S.F) (u : ℝ) :=
  S.c.hbar / (S.c.G * (C.scene v).mass u) ^ 2 * C.κ

namespace Physical

variable (h : C.Physical)
include h

theorem episode (v : Trial S.F) :
    Episode S.c C.bath C.envelope C.κ (S.F.tolerance v.k)
      (C.scene v).start (C.scene v).stop (C.scene v).mass (S.energy v.ψ) (S.spectrum v.ψ) := by
  obtain ⟨ha, hab, _, hm, hlarge, ht⟩ := h.slow v
  have hp (u) (hu : u ∈ Set.Ioo (C.scene v).start (C.scene v).stop) :
      0 < (C.scene v).mass u := by
    have hh := S.c.planck_pos.trans_le (hlarge u (Set.Ioo_subset_Icc_self hu))
    exact pos_of_mul_pos_right hh (h.setup.error v.k).1.le
  refine ⟨hab, h.greybody, h.integrable_error, hm, hp, ⟨S.mass v.ψ, ?_⟩,
    fun u hu => (ht u hu).1.total, fun u hu => ?_, fun u hu => (ht u hu).1.exhaustive⟩
  · intro u hu
    exact ((h.ledger v).2 u (ha.trans hu.1)).2
  · exact (ht u hu).2.1.matches (mul_pos S.c.gravity (hp u hu)) (h.setup.error v.k).1.le
      h.integrable_error (ht u hu).1

theorem thermal (v : Trial S.F) {u : ℝ} (hu : C.During v u)
    (s : Species) (l : ℕ) {ω : ℝ} (hw : 0 < ω) :
    let X := C.scene v
    let x := S.c.G * X.mass u * ω
    |S.spectrum v.ψ u s l ω -
      C.bath.Γ s l x / (Real.exp (S.c.hbar * ω / S.c.temperature (X.mass u)) - 1)| ≤
      S.F.tolerance v.k * C.envelope s l x := by
  have e := h.episode v
  have hb := e.comparison u hu s l ω hw
  rw [C.bath.thermal S.c (e.positive u hu) s l ω] at hb
  exact hb

theorem mass_loss (v : Trial S.F) {u : ℝ} (hu : C.During v u) :
    deriv (C.scene v).mass u < 0 ∧
      |deriv (C.scene v).mass u + C.refPower v u| ≤ S.F.tolerance v.k * C.refPower v u := by
  have e := h.episode v
  have hp : 0 < C.refPower v u :=
    mul_pos (div_pos S.c.quantum (sq_pos_of_pos (mul_pos S.c.gravity (e.positive u hu))))
      h.greybody.positive
  refine ⟨?_, e.mass_rate hu⟩
  have hr : |deriv (C.scene v).mass u + C.refPower v u| ≤ S.F.tolerance v.k * C.refPower v u :=
    e.mass_rate hu
  have ht := (le_abs_self _).trans_lt (hr.trans_lt (mul_lt_of_lt_one_left hp
    (h.setup.error v.k).2))
  linarith

theorem cubic (v : Trial S.F) :
    let X := C.scene v
    let q := S.c.hbar * C.κ / S.c.G ^ 2
    |X.mass X.stop ^ 3 - X.mass X.start ^ 3 + 3 * q * (X.stop - X.start)| ≤
      3 * |q| * S.F.tolerance v.k * (X.stop - X.start) :=
  (h.episode v).cubic

/-- The fractional change per gravitational crossing time is small as
a consequence of the power estimate and the lower bound on the mass. -/
theorem slow_bound (v : Trial S.F) {u : ℝ} (hu : C.During v u) :
    |S.c.G * deriv (C.scene v).mass u| ≤ 2 * C.κ * S.F.tolerance v.k ^ 2 := by
  let m := (C.scene v).mass u
  have hm : 0 < m := (h.episode v).positive u hu
  have he := h.setup.error v.k
  have hg := S.c.gravity
  have hk := h.greybody.positive
  have hh := S.c.quantum
  have hp : 0 < C.refPower v u :=
    mul_pos (div_pos hh (sq_pos_of_pos (mul_pos hg hm))) hk
  obtain ⟨hd, hb⟩ := h.mass_loss v hu
  have ht : |deriv (C.scene v).mass u| ≤ 2 * C.refPower v u := by
    rw [abs_of_neg hd]
    linarith [(abs_le.mp hb).1, mul_lt_of_lt_one_left hp he.2]
  have hl : S.c.planck ≤ S.F.tolerance v.k * m :=
    (h.slow v).2.2.2.2.1 u (Set.Ioo_subset_Icc_self hu)
  have hs := (sq_le_sq₀ S.c.planck_pos.le (mul_pos he.1 hm).le).mpr hl
  rw [Constants.planck, Real.sq_sqrt (div_pos hh hg).le, mul_pow] at hs
  rw [abs_mul, abs_of_pos hg]
  refine (mul_le_mul_of_nonneg_left ht hg.le).trans ?_
  calc
    _ = 2 * C.κ * ((S.c.hbar / S.c.G) / m ^ 2) := by
      change S.c.G * (2 * (S.c.hbar / (S.c.G * m) ^ 2 * C.κ)) = _
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hm)).mpr hs) (by positivity)

theorem scaled_spectrum (v : ℕ → Trial S.F) (k : ∀ n, (v n).k = n)
    (u : ℕ → ℝ) (hu : ∀ n, C.During (v n) (u n)) (s : Species) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => S.spectrum (v n).ψ (u n) s l
      (x / (S.c.G * (C.scene (v n)).mass (u n)))) atTop
        (𝓝 (C.bath.Γ s l x / (Real.exp (8 * Real.pi * x) - 1))) := by
  rw [← C.bath.stationary_eq, Metric.tendsto_nhds]
  intro δ hδ
  have ht := h.setup.accuracy.mul_const (C.envelope s l x)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  have e := h.episode (v n)
  have hr := mul_pos S.c.gravity (e.positive (u n) (hu n))
  have hb := e.comparison (u n) (hu n) s l _ (div_pos hx hr)
  rw [mul_div_cancel₀ _ hr.ne', k] at hb
  rw [Real.dist_eq]
  exact hb.trans_lt hn

theorem adiabatic (v : ℕ → Trial S.F) (k : ∀ n, (v n).k = n)
    (u : ℕ → ℝ) (hu : ∀ n, C.During (v n) (u n)) :
    Tendsto (fun n => S.c.G * deriv (C.scene (v n)).mass (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have ht := (h.setup.accuracy.pow 2).const_mul (2 * C.κ)
  rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  have hb := h.slow_bound (v n) (hu n)
  rw [k] at hb
  rw [Real.dist_eq, sub_zero]
  exact hb.trans_lt hn

theorem emitted_nonneg (v : Trial S.F) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.energy v.ψ t := by
  have ho := ((h.ledger v).2 t ht).1.1
  apply ge_of_tendsto (EvaporationRadiation.read_energy S.D ho)
  filter_upwards [ho.1] with n hn
  refine Finset.sum_nonneg fun i _ => ?_
  exact S.D.outgoing.nonneg S.c.hbar S.c.quantum.le
    (x := S.D.history n t v.ψ i) (u := S.D.outgoing.frequency ⟨_,hn i⟩) ⟨hn i,rfl⟩

theorem mass_le (v : Trial S.F) {t : ℝ} (ht : 0 ≤ t) :
    (C.scene v).mass t ≤ S.mass v.ψ :=
  (le_add_of_nonneg_right (h.emitted_nonneg v ht)).trans_eq ((h.ledger v).2 t ht).2

/-- The slow interval emits a fixed fraction of the incident energy
in the large-mass limit. Its duration and a pointwise flux lower bound
are both needed. No endpoint hypothesis is used. -/
theorem emitted_fraction (v : Trial S.F) :
    let X := C.scene v
    (1 - S.F.tolerance v.k) * C.κ * S.F.fraction * S.mass v.ψ ≤
      S.energy v.ψ X.stop - S.energy v.ψ X.start := by
  intro X
  obtain ⟨ha,hab,hd,hc,_⟩ := h.slow v
  have e := h.episode v
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope X.mass (deriv X.mass) hab hc
    (fun _ ht => (e.balance ht).differentiableAt.hasDerivAt)
  have hm : 0 < X.mass t := e.positive t ht
  have h0 := h.setup.positive v
  have hG := S.c.gravity
  have hh := S.c.quantum
  have hk := h.greybody.positive
  have hε := (h.setup.error v.k).2
  have hp : S.c.hbar / (S.c.G * S.mass v.ψ) ^ 2 * C.κ ≤ C.refPower v t :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hh.le
      (sq_pos_of_pos (mul_pos hG hm))
      (pow_le_pow_left₀ (mul_pos hG hm).le
        (mul_le_mul_of_nonneg_left (h.mass_le v (ha.trans ht.1.le)) hG.le) 2)) hk.le
  have hr : (1 - S.F.tolerance v.k) * (S.c.hbar / (S.c.G * S.mass v.ψ) ^ 2 * C.κ)
      ≤ -deriv X.mass t := by
    refine (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hε.le)).trans ?_
    have hrate := (h.mass_loss v ht).2
    change |deriv X.mass t + C.refPower v t| ≤ _ at hrate
    linarith [(abs_le.mp hrate).2]
  have hdiff : X.mass X.stop - X.mass X.start =
      deriv X.mass t * (X.stop - X.start) :=
    ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm
  calc
    _ = (1 - S.F.tolerance v.k) * (S.c.hbar / (S.c.G * S.mass v.ψ) ^ 2 * C.κ) *
        (S.F.fraction * (S.c.G ^ 2 * S.mass v.ψ ^ 3 / S.c.hbar)) := by field_simp
    _ ≤ -deriv X.mass t * (X.stop - X.start) :=
      mul_le_mul hr hd (mul_nonneg h.setup.duration.le (by positivity))
        ((mul_nonneg (sub_nonneg.mpr hε.le) (by positivity)).trans hr)
    _ = _ := by
      have h₁ : X.mass X.start + S.energy v.ψ X.start = S.mass v.ψ :=
        ((h.ledger v).2 _ ha).2
      have h₂ : X.mass X.stop + S.energy v.ψ X.stop = S.mass v.ψ :=
        ((h.ledger v).2 _ (ha.trans hab.le)).2
      linarith only [hdiff, h₁, h₂]

end Physical
end
end Theory.EvaporationCollapse.Comparison
