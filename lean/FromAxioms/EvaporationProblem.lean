import FromAxioms.EvaporationCollapse
import FromAxioms.EvaporationIncoming
import FromAxioms.EvaporationVerdict

/-!
# Does an independently specified collapse theory return all information?

A particular theory and its measurement conventions are fixed first.
Either answer requires the same collapse, field, flux, and limiting
results. A theory for which those checks fail answers neither question.
This file gives reductions and proves consequences of the hypotheses.
It does not construct a microscopic theory satisfying them.
-/

namespace FromAxioms.EvaporationProblem
open Filter EvaporationCollapse EvaporationDynamics EvaporationOrder EvaporationTests
open EvaporationOperators EvaporationDensity EvaporationVerdict EvaporationEnergy
open EvaporationChannel EvaporationRecords EvaporationRadiation EvaporationIncoming
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

/-- A comparison with semiclassical physics and a limiting procedure
for a specific microscopic input. No radiation channel is an argument. -/
structure Evidence (S : Setup H K J) where
  calibration : Comparison S
  order : Procedure
  modes : Type
  basis : HilbertBasis modes ℂ K

variable {S : Setup H K J}

/-- The energy sum must converge on the entire incoming generator
domain. For the reversed order its inner limits must exist. No
separate late-time limit for either term of the sum is assumed. -/
def Accounted (S : Setup H K J) (p : Procedure) : Prop :=
  ∀ ψ ∈ S.D.incoming.frequency.domain,
    ((∀ᶠ z in p.tail, ∀ i, S.D.history z.1 z.2 ψ i ∈ S.D.outgoing.frequency.domain) ∧
      Tendsto (S.measuredEnergy ψ) p.tail (𝓝 (S.mass ψ))) ∧
    (p = .lateFirst → ∀ n : ℕ,
      (∀ᶠ t in atTop, ∀ i, S.D.history n t ψ i ∈ S.D.outgoing.frequency.domain) ∧
      Cauchy (map (fun t => S.measuredEnergy ψ (n,t)) atTop))

theorem accounted_first {C : Comparison S} (h : C.Physical) :
    Accounted S Procedure.cutoffFirst := by
  intro ψ hd
  refine ⟨⟨?_,?_⟩,by simp⟩
  · rw [Procedure.tail, eventually_map, eventually_curry_iff]
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (h.setup.balance ψ hd t ht).1.1
  · exact (cutoff_then_time (f := S.measuredEnergy ψ) (g := fun _ => S.mass ψ)
      (fun _ ht => h.setup.detectors hd ht)).mpr tendsto_const_nhds

structure Valid (e : Evidence S) : Prop where
  physical : e.calibration.Physical
  limits : Certified (J := J) e.basis e.order S.D.emission
  accounted : Accounted S e.order

def Qualified (S : Setup H K J) : Prop := ∃ e : Evidence S, Valid e

def Unitary (S : Setup H K J) (p : Procedure) : Prop :=
  Returns p.tail S.D.emission S.D.incoming.flow.U S.D.outgoing.flow.U

/-- Positive and negative claims are separated so that proving a
failure of a physical premise cannot count as proving information loss. -/
def Recovery (S : Setup H K J) : Prop := ∃ e : Evidence S, Valid e ∧ Unitary S e.order

def Failure (S : Setup H K J) : Prop := ∃ e : Evidence S, Valid e ∧ ¬ Unitary S e.order

/-- All tests here are on the regulated evolution derived from S.D.
The anchor is a single fixed nonzero collapse state. -/
def Check (e : Evidence S) (a : H) : Prop :=
  NoRemnant e.order.tail S.D.emission ∧
  QubitWindows e.order.tail S.D.emission e.basis a ∧
  GeneratorTest S.D.incoming S.D.outgoing e.order.tail S.D.emission

def Witness (e : Evidence S) : Prop :=
  Obstruction e.order.tail S.D.emission S.D.incoming.flow.U S.D.outgoing.flow.U

namespace Valid
variable {e : Evidence S} (h : Valid e)
include h

theorem first : Valid { e with order := Procedure.cutoffFirst } :=
  ⟨h.physical, certify_first h.limits.continuum h.limits.tracked_first, accounted_first h.physical⟩

theorem order : Unitary S e.order ↔ Unitary S Procedure.cutoffFirst := by
  let _ := h.physical.setup.nontrivial
  exact h.limits.order_independent _ _

theorem positive (a : H) (ha : a ≠ 0) : Unitary S e.order ↔ Check e a := by
  let _ := h.physical.setup.nontrivial
  exact generator_criterion S.D.incoming S.D.outgoing h.limits.final a ha

theorem negative : ¬ Unitary S e.order ↔ Witness e := by
  let _ := h.physical.setup.nontrivial
  exact obstruction _ _ h.limits.final

/-- This conclusion holds on both sides of the unitarity question. -/
theorem channel {R : Type} [Fintype R] {ρ : Joint R H →L[ℂ] Joint R H} (hr : State ρ) :
    ∃! σ, State σ ∧ TensorIdentity e.order.tail S.D.emission ρ σ ∧
      Observed e.order.tail S.D.emission ρ σ :=
  EvaporationChannel.complete h.limits.final hr

/-- The localized-object probability is measured on the evolved
microscopic state and lies in [0,1]. -/
theorem localized (ψ : H) (hu : ‖ψ‖ = 1) :
    let q := remnant e.order.tail S.D.emission ψ
    q ∈ Set.Icc (0 : ℝ) 1 ∧
    Tendsto (fun z : Sample => ‖S.inventory.localized z.1 (S.D.history z.1 z.2 ψ)‖ ^ 2)
      e.order.tail (𝓝 q) := by
  refine ⟨h.limits.final.probability ψ hu, ?_⟩
  exact (h.limits.final.remnant_limit ψ hu).congr' (.of_forall fun z =>
    (h.physical.setup.records.local_probability z.1 z.2 ψ).symm)

/-- A common asymptotic hidden state is forced, even when individual
inaccessible components carry arbitrarily little energy. -/
theorem decoupling (hu : Unitary S e.order) : CommonRay e.order.tail S.D.emission := by
  let _ := h.physical.setup.nontrivial
  obtain ⟨_, V, _, hv⟩ := (endpoint _ _ h.limits.final).mp hu
  exact common_of_isometry V (matrix S.D.emission h.limits.final.matrix_cauchy) hv

/-- All density operators are propagated by conjugation with the same
isometry. Its action also intertwines the unbounded energy operators. -/
theorem consequence (hu : Unitary S e.order) :
    (∀ ψ, ‖ψ‖ = 1 → remnant e.order.tail S.D.emission ψ = 0) ∧
    ∃ V : H →ₗᵢ[ℂ] K,
      (∀ x y, S.D.incoming.Acts x y → S.D.outgoing.Acts (V x) (V y)) ∧
      (∀ ψ ∈ S.D.incoming.frequency.domain, S.D.outgoing.energy S.c.hbar (V ψ) = S.mass ψ) ∧
      ∀ (R : Type) [Fintype R] (ρ : Joint R H →L[ℂ] Joint R H), State ρ →
        TensorIdentity e.order.tail S.D.emission ρ (conjugation V ρ) ∧
        Observed e.order.tail S.D.emission ρ (conjugation V ρ) := by
  obtain ⟨hr,V,hv,ht⟩ := hu
  exact ⟨hr,V,fun _ _ => S.D.incoming.transport S.D.outgoing V hv,
    fun _ hx => S.D.incoming.preserves_energy S.D.outgoing S.c.hbar V hv hx,
    fun R _ ρ hρ => ⟨ht R ρ hρ, ((observed_iff h.limits.final hρ).mpr (ht R ρ hρ)).1⟩⟩

/-- The input Hamiltonian cannot leave every time translate of a fresh
trial in the subspace of fresh preparations. Otherwise that orbit would
give a permanent vacuum signal, contradicting recovery at positive
incident energy. -/
theorem leaves_preparations (hu : Unitary S e.order) (v : Trial S.F) :
    ∃ t : ℝ, S.D.incoming.flow.U t v.ψ ∉ S.F.preparations := by
  have ha := h.physical.setup
  let _ := ha.nontrivial
  obtain ⟨_,V,hV,hk⟩ := (endpoint _ _ h.limits.tracked_first).mp (h.order.mp hu)
  by_contra! hs
  let U := S.D.incoming.flow.U
  let W := S.D.outgoing.flow.U
  let x := S.P.vacuum
  have hx : ∀ t, W t x = x := S.P.vacuum_fixed S.D.outgoing ha.radiation
  have fv (t : ℝ) : U t v.ψ = v.ψ := by
    let p := U t v.ψ - v.ψ
    have hp (s : ℝ) : U s p ∈ S.F.preparations := by
      simp only [p, U, map_sub, ← S.D.incoming.flow.add]
      exact S.F.preparations.sub_mem (hs _) (hs _)
    have hf := ha.past.frozen h.limits.tracked_first.matrix_cauchy p x hx
      (fun s => by simpa only [LinearIsometryEquiv.norm_map] using ha.empty (U s p) (hp s))
    have hz : ⟪x,V p⟫_ℂ = 0 := by
      have hi : ⟪x,W t (V v.ψ)⟫_ℂ = ⟪x,V v.ψ⟫_ℂ := by
        simpa only [hx t] using (W t).inner_map_map x (V v.ψ)
      rw [show p = U t v.ψ - v.ψ from rfl, map_sub, inner_sub_right, hV, hi, sub_self]
    unfold late at hf
    rw [hk, hz, zero_mul] at hf
    have h0 : p = 0 := norm_eq_zero.mp (by
      exact_mod_cast (sq_eq_zero_iff.mp hf.symm))
    exact sub_eq_zero.mp h0
  have hzero : S.D.incoming.Acts v.ψ 0 := by
    rw [Hamiltonian.acts_iff]
    have eq : (fun t => S.D.incoming.flow.U t v.ψ) = fun _ => v.ψ := funext fv
    rw [eq, smul_zero]
    exact hasDerivAt_const _ _
  have hm := ha.positive v
  rw [Setup.mass, S.D.incoming.energy_eq _ hzero, inner_zero_right, Complex.zero_re,
    mul_zero] at hm
  exact lt_irrefl _ hm

end Valid

theorem recovery_iff :
    Recovery S ↔ ∃ e : Evidence S, Valid e ∧ ∃ a : H, a ≠ 0 ∧ Check e a := by
  constructor
  · rintro ⟨e,h,hu⟩
    let _ := h.physical.setup.nontrivial
    obtain ⟨a,ha⟩ := exists_ne (0 : H)
    exact ⟨e,h,a,ha,(h.positive a ha).mp hu⟩
  · rintro ⟨e,h,a,ha,hc⟩
    exact ⟨e,h,(h.positive a ha).mpr hc⟩

theorem failure_iff : Failure S ↔ ∃ e : Evidence S, Valid e ∧ Witness e :=
  exists_congr fun _ => and_congr_right fun h => h.negative

theorem recovery_fixed : Recovery S ↔ Qualified S ∧ Unitary S Procedure.cutoffFirst := by
  constructor
  · rintro ⟨e,h,hu⟩
    exact ⟨⟨e,h⟩, h.order.mp hu⟩
  · rintro ⟨⟨e,h⟩,hu⟩
    exact ⟨e,h,h.order.mpr hu⟩

theorem failure_fixed : Failure S ↔ Qualified S ∧ ¬ Unitary S Procedure.cutoffFirst := by
  constructor
  · rintro ⟨e,h,hu⟩
    exact ⟨⟨e,h⟩, fun hc => hu (h.order.mpr hc)⟩
  · rintro ⟨⟨e,h⟩,hu⟩
    exact ⟨e,h,fun hc => hu (h.order.mp hc)⟩

/-- Two choices of admissible evidence for the same experiment cannot
give different answers. -/
theorem exclusive (hr : Recovery S) (hf : Failure S) : False :=
  (failure_fixed.mp hf).2 (recovery_fixed.mp hr).2

/-- Calibrated experiments and the two stages of convergence suffice
to define the problem. No candidate limiting map is needed. -/
theorem qualified_iff :
    Qualified S ↔ (∃ C : Comparison S, C.Physical) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℂ K),
        FirstStage (I := J) b .cutoffFirst S.D.emission ∧
        Tracked b Procedure.cutoffFirst.tail S.D.emission := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨⟨e.calibration,h.physical⟩,e.modes,e.basis,h.limits.continuum,h.limits.tracked_first⟩
  · rintro ⟨⟨C,h⟩,ι,b,hi,ho⟩
    exact ⟨⟨C,.cutoffFirst,ι,b⟩,h,certify_first hi ho,accounted_first h⟩

/-- A direct positive goal involving only regulated measurements,
generators and the physical comparison. Final probability conservation
is a consequence of these tests. -/
def PositiveTests (S : Setup H K J) : Prop :=
  (∃ C : Comparison S, C.Physical) ∧
  ∃ (ι : Type) (b : HilbertBasis ι ℂ K),
    FirstStage (I := J) b .cutoffFirst S.D.emission ∧
    KernelCauchy Procedure.cutoffFirst.tail S.D.emission ∧
    NoRemnant Procedure.cutoffFirst.tail S.D.emission ∧
    (∃ a : H, a ≠ 0 ∧ QubitWindows Procedure.cutoffFirst.tail S.D.emission b a) ∧
    GeneratorTest S.D.incoming S.D.outgoing Procedure.cutoffFirst.tail S.D.emission

theorem positive_tests : Recovery S ↔ PositiveTests S := by
  constructor
  · rintro ⟨e,h,hu⟩
    let _ := h.physical.setup.nontrivial
    obtain ⟨a,ha⟩ := exists_ne (0 : H)
    obtain ⟨hr,hq,hg⟩ := (h.first.positive a ha).mp (h.order.mp hu)
    exact ⟨⟨e.calibration,h.physical⟩,e.modes,e.basis,h.limits.continuum,
      h.limits.tracked_first.matrix_cauchy,hr,⟨a,ha,hq⟩,hg⟩
  · rintro ⟨⟨C,h⟩,ι,b,hi,hc,hr,⟨a,ha,hq⟩,hg⟩
    have ho : Tracked b Procedure.cutoffFirst.tail S.D.emission :=
      ⟨hc,fun ψ hψ => (hr ψ hψ).cauchy_map,trace_of_qubit b hc hq⟩
    let e : Evidence S := ⟨C,.cutoffFirst,ι,b⟩
    have hv : Valid e := ⟨h,certify_first hi ho,accounted_first h⟩
    exact ⟨e,hv,(hv.positive a ha).mpr ⟨hr,hq,hg⟩⟩

/-- A direct negative goal. In particular a failure of tightness at
either stage does not by itself establish a negative answer. -/
def NegativeTests (S : Setup H K J) : Prop :=
  (∃ C : Comparison S, C.Physical) ∧
  (∃ (ι : Type) (b : HilbertBasis ι ℂ K),
    FirstStage (I := J) b .cutoffFirst S.D.emission ∧
    Tracked b Procedure.cutoffFirst.tail S.D.emission) ∧
  Obstruction Procedure.cutoffFirst.tail S.D.emission S.D.incoming.flow.U S.D.outgoing.flow.U

theorem negative_tests : Failure S ↔ NegativeTests S := by
  constructor
  · rintro ⟨e,h,hu⟩
    have hn : ¬ Unitary S Procedure.cutoffFirst := fun hc => hu (h.order.mpr hc)
    exact ⟨⟨e.calibration,h.physical⟩,
      ⟨e.modes,e.basis,h.limits.continuum,h.limits.tracked_first⟩,h.first.negative.mp hn⟩
  · rintro ⟨⟨C,h⟩,⟨ι,b,hi,ho⟩,hw⟩
    let e : Evidence S := ⟨C,.cutoffFirst,ι,b⟩
    have hv : Valid e := ⟨h,certify_first hi ho,accounted_first h⟩
    exact ⟨e,hv,hv.negative.mpr hw⟩

/-- A smaller positive test using just the derivative at the origin
of one nonzero limiting correlation. The anchor can be fixed in
advance. Its radiation test vector is fixed before varying time. -/
theorem one_clock {a : H} (ha : a ≠ 0) :
    Recovery S ↔ (∃ C : Comparison S, C.Physical) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℂ K),
        FirstStage (I := J) b .cutoffFirst S.D.emission ∧
        KernelCauchy Procedure.cutoffFirst.tail S.D.emission ∧
        NoRemnant Procedure.cutoffFirst.tail S.D.emission ∧
        QubitWindows Procedure.cutoffFirst.tail S.D.emission b a ∧
        ∃ x, Clock S.D a x := by
  constructor
  · rintro ⟨e,h,hu⟩
    let _ := h.physical.setup.nontrivial
    have ht := h.limits.tracked_first
    exact ⟨⟨e.calibration,h.physical⟩,e.modes,e.basis,h.limits.continuum,ht.matrix_cauchy,
      (h.physical.setup.past.single_clock ht ha).mp (h.order.mp hu)⟩
  · rintro ⟨⟨C,h⟩,ι,b,hi,hc,hr,hp,hk⟩
    let _ := h.setup.nontrivial
    have ht : Tracked b Procedure.cutoffFirst.tail S.D.emission :=
      ⟨hc,fun ψ hψ => (hr ψ hψ).cauchy_map,trace_of_qubit b hc hp⟩
    let e : Evidence S := ⟨C,.cutoffFirst,ι,b⟩
    have hv : Valid e := ⟨h,certify_first hi ht,accounted_first h⟩
    exact ⟨e,hv,(h.setup.past.single_clock ht ha).mpr ⟨hr,hp,hk⟩⟩

/-- Only a qualified experiment has a verdict. An unphysical setup
cannot decide the problem by failure of its prerequisites. -/
theorem verdict : Qualified S ↔ Recovery S ∨ Failure S := by
  rw [recovery_fixed, failure_fixed, ← and_or_left]
  exact (and_iff_left (Classical.em _)).symm

/-- Bundle the Hilbert spaces and cutoff alphabets when quantifying
over microscopic experiments. There is no validity proof in this data. -/
structure Experiment where
  input : Type
  output : Type
  labels : ℕ → Type
  [inputNorm : NormedAddCommGroup input]
  [inputSpace : InnerProductSpace ℂ input]
  [inputComplete : CompleteSpace input]
  [outputNorm : NormedAddCommGroup output]
  [outputSpace : InnerProductSpace ℂ output]
  [outputComplete : CompleteSpace output]
  [finite : ∀ n, Fintype (labels n)]
  setup : Setup input output labels

attribute [instance] Experiment.inputNorm Experiment.inputSpace Experiment.inputComplete
  Experiment.outputNorm Experiment.outputSpace Experiment.outputComplete Experiment.finite

/-- Does this specialization have any model at all? -/
def Realizable : Prop := ∃ E : Experiment, Qualified E.setup

/-- Is the answer positive in at least one model? -/
def Possible : Prop := ∃ E : Experiment, Recovery E.setup

/-- Is there a calibrated countermodel? -/
def Countermodel : Prop := ∃ E : Experiment, Failure E.setup

/-- Do the physical and limiting tests alone force the answer?
Existence is part of the statement to prevent vacuity. -/
def Forced : Prop :=
  Realizable ∧ ∀ E : Experiment, Qualified E.setup → Recovery E.setup

theorem realizable_iff : Realizable ↔ Possible ∨ Countermodel := by
  simp only [Realizable, Possible, Countermodel, verdict, exists_or]

/-- One positive example is not sufficient for this stronger claim.
The two witnesses here may have different spaces and dynamics. -/
theorem forced_iff : Forced ↔ Possible ∧ ¬ Countermodel := by
  constructor
  · rintro ⟨⟨E,he⟩,h⟩
    refine ⟨⟨E,h E he⟩,?_⟩
    rintro ⟨F,hf⟩
    exact exclusive (h F (verdict.mpr (.inr hf))) hf
  · rintro ⟨⟨E,he⟩,hn⟩
    refine ⟨⟨E,verdict.mpr (.inl he)⟩,?_⟩
    intro F hf
    exact (verdict.mp hf).resolve_right fun h => hn ⟨F,h⟩

theorem forced_tests :
    Forced ↔ (∃ E : Experiment, PositiveTests E.setup) ∧
      ¬ ∃ E : Experiment, NegativeTests E.setup := by
  simp only [forced_iff, Possible, Countermodel, positive_tests, negative_tests]

end
end FromAxioms.EvaporationProblem

/-!
## A late-time energy consequence of recovery

Trace convergence does not generally imply convergence of the
expectation of an unbounded Hamiltonian. Here positivity gives a
bounded rank-two test which saturates the initial energy in the
proposed outgoing state. The finite-time ledger supplies the other
inequality. No mass-loss law is continued past its range of validity.
-/

namespace FromAxioms.EvaporationMass
open Filter EvaporationCollapse EvaporationDynamics EvaporationOrder EvaporationTests
open EvaporationProblem EvaporationRadiation EvaporationVerdict EvaporationRecords
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

section Forms

variable (B : Hamiltonian K)

theorem symmetric {x u y v : K} (h : B.Acts x u) (g : B.Acts y v) :
    ⟪u,y⟫_ℂ = ⟪x,v⟫_ℂ := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := g
  have hs : B.frequency.IsFormalAdjoint B.frequency := by
    rw [← B.generator_eq]
    exact Stone.symmetric B.flow
  exact hs ⟨x,hx⟩ ⟨y,hy⟩

theorem subtract {x u y v : K} (h : B.Acts x u) (g : B.Acts y v) (z : ℂ) :
    B.Acts (y - z • x) (v - z • u) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := g
  refine ⟨B.frequency.domain.sub_mem hy (B.frequency.domain.smul_mem z hx), ?_⟩
  change B.frequency ((⟨y,hy⟩ : B.frequency.domain) - z • (⟨x,hx⟩ : B.frequency.domain)) = _
  rw [LinearPMap.map_sub, LinearPMap.map_smul]

/-- Subtract the component in the proposed outgoing ray.
The two cross terms are measurable using bounded observables. -/
theorem projection (ℏ : ℝ) {x u y v : K} (h : B.Acts x u) (g : B.Acts y v) :
    B.energy ℏ (y - ⟪x,y⟫_ℂ • x) =
      B.energy ℏ y - ℏ * (2 * (⟪u,y⟫_ℂ * ⟪y,x⟫_ℂ).re -
        (⟪x,u⟫_ℂ).re * (⟪x,y⟫_ℂ * ⟪y,x⟫_ℂ).re) := by
  rw [B.energy_eq ℏ (subtract B h g _), B.energy_eq ℏ g]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    ← symmetric B h g, ← inner_conj_symm y u, ← inner_conj_symm y x,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

end Forms

def lower (ℏ : ℝ) (x u : K) (F : K → K → ℂ) :=
  ℏ * (2 * (F u x).re - (⟪x,u⟫_ℂ).re * (F x x).re)

omit [CompleteSpace K] in
theorem lower_limit {α : Type} {L : Filter α} (ℏ : ℝ) (x u : K)
    {F : α → K → K → ℂ} {f : K → K → ℂ}
    (h : ∀ y z, Tendsto (fun i => F i y z) L (𝓝 (f y z))) :
    Tendsto (fun i => lower ℏ x u (F i)) L (𝓝 (lower ℏ x u f)) :=
  (((Complex.continuous_re.tendsto _ |>.comp (h u x)).const_mul 2).sub
    ((Complex.continuous_re.tendsto _ |>.comp (h x x)).const_mul (⟪x,u⟫_ℂ).re)).const_mul ℏ

omit [CompleteSpace K] in
theorem saturated (ℏ : ℝ) (x u : K) (hx : ‖x‖ = 1)
    {f : K → K → ℂ} (h : ∀ y z, f y z = ⟪y,x⟫_ℂ * ⟪x,z⟫_ℂ) :
    lower ℏ x u f = ℏ * (⟪x,u⟫_ℂ).re := by
  have he : ⟪x,x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
  rw [lower, h, h, he, mul_one, one_mul, Complex.one_re, mul_one, ← inner_conj_symm u x,
    Complex.conj_re]
  ring

variable (D : Theory H K J)

/-- The energy in the part of each outgoing vector perpendicular to x. -/
def transverse (ℏ : ℝ) (ψ : H) (x : K) (z : Sample) :=
  ∑ i, D.outgoing.energy ℏ ((D.emission z).op i ψ - ⟪x, (D.emission z).op i ψ⟫_ℂ • x)

theorem split (ℏ : ℝ) (hℏ : 0 ≤ ℏ) (ψ : H) {x u : K} (hx : D.outgoing.Acts x u)
    (t : ℝ) (n : ℕ) (hd : ∀ i, D.history n t ψ i ∈ D.outgoing.frequency.domain) :
    0 ≤ transverse D ℏ ψ x (n,t) ∧
    transverse D ℏ ψ x (n,t) = energyAt D D.outgoing ℏ ψ t n -
      lower ℏ x u ((D.emission (n,t)).radiation ψ ψ) := by
  let T := D.emission (n,t)
  have he (i) : T.op i ψ = D.outgoing.flow.U (-t) (D.history n t ψ i) :=
    EvaporationReadout.op _ _ _ _ _
  have hg (i) : ∃ v, D.outgoing.Acts (T.op i ψ) v := by
    rw [he]
    exact ⟨_, Hamiltonian.translate D.outgoing (x := D.history n t ψ i)
      (u := D.outgoing.frequency ⟨_, hd i⟩) ⟨hd i,rfl⟩ (-t)⟩
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    obtain ⟨v,hv⟩ := hg i
    exact Hamiltonian.nonneg _ ℏ hℏ (subtract D.outgoing hx hv _)
  · have hr (a b : K) : T.radiation ψ ψ a b =
        ∑ i, ⟪a,T.op i ψ⟫_ℂ * ⟪T.op i ψ,b⟫_ℂ := by
      rw [← T.gram]
      simp only [PiLp.inner_apply, RCLike.inner_apply, Emission.slice_apply, inner_conj_symm]
    change _ = _ - lower ℏ x u (T.radiation ψ ψ)
    rw [lower, hr, hr, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum, energyAt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨v,hv⟩ := hg i
    have ht : D.outgoing.energy ℏ (T.op i ψ) =
        D.outgoing.energy ℏ (D.history n t ψ i) := by
      rw [he, Hamiltonian.invariant _ _ _ (hd i)]
    exact (projection D.outgoing ℏ hx hv).trans (congrArg (· - _) ht)

variable {S : Setup H K J} {e : Evidence S}

/-- In any admitted limiting procedure a recovered state must take
all the energy. In addition to the ordinary probability test, the
part transverse to its ray must vanish in mean energy. -/
theorem energetic (h : Valid e) (hu : Unitary S e.order) :
    ∃ V : H →ₗᵢ[ℂ] K, (∀ t ψ, V (S.D.incoming.flow.U t ψ) = S.D.outgoing.flow.U t (V ψ)) ∧
      (∀ ψ χ x y, kernel e.order.tail S.D.emission ψ χ x y = ⟪x,V ψ⟫_ℂ * ⟪V χ,y⟫_ℂ) ∧
      ∀ ψ ∈ S.D.incoming.frequency.domain, ‖ψ‖ = 1 →
        Tendsto (fun z => (S.D.emission z).residual ψ) e.order.tail (𝓝 0) ∧
        Tendsto (fun z : Sample => energyAt S.D S.D.outgoing S.c.hbar ψ z.2 z.1)
          e.order.tail (𝓝 (S.mass ψ)) ∧
        Tendsto (transverse S.D S.c.hbar ψ (V ψ)) e.order.tail (𝓝 0) := by
  let _ := h.physical.setup.nontrivial
  obtain ⟨_,V,hv,hk⟩ := (endpoint _ _ h.limits.final).mp hu
  refine ⟨V,hv,hk,?_⟩
  intro ψ hd hunit
  let x := V ψ
  let y := S.D.incoming.frequency ⟨ψ,hd⟩
  let u := V y
  have hi : S.D.incoming.Acts ψ y := ⟨hd,rfl⟩
  have hx : S.D.outgoing.Acts x u := S.D.incoming.transport S.D.outgoing V hv hi
  have hn : ‖x‖ = 1 := (V.norm_map _).trans hunit
  let f := fun z : Sample => lower S.c.hbar x u ((S.D.emission z).radiation ψ ψ)
  let r := fun z : Sample => (S.D.emission z).residual ψ
  let a := fun z : Sample => energyAt S.D S.D.outgoing S.c.hbar ψ z.2 z.1
  let d := transverse S.D S.c.hbar ψ x
  have hf : Tendsto f e.order.tail (𝓝 (S.mass ψ)) := by
    have ht := lower_limit S.c.hbar x u
      (F := fun z => (S.D.emission z).radiation ψ ψ)
      (f := kernel e.order.tail S.D.emission ψ ψ)
      (matrix S.D.emission h.limits.final.matrix_cauchy ψ ψ)
    rw [saturated S.c.hbar x u hn (hk ψ ψ)] at ht
    have hm : S.mass ψ = S.c.hbar * (⟪x,u⟫_ℂ).re := by
      rw [Setup.mass, S.D.incoming.energy_eq S.c.hbar hi]
      unfold x u
      rw [V.inner_map_map]
    rw [hm]
    exact ht
  obtain ⟨hd',he⟩ := (h.accounted ψ hd).1
  change Tendsto (fun z => r z + a z) e.order.tail (𝓝 (S.mass ψ)) at he
  have hz : Tendsto (fun z => r z + a z - f z) e.order.tail (𝓝 0) := by
    simpa only [sub_self] using he.sub hf
  have hr : ∀ z, 0 ≤ r z := fun z =>
    Finset.sum_nonneg fun j _ => mul_nonneg ((S.D.emission z).nonneg j) (sq_nonneg _)
  have hs : ∀ᶠ z in e.order.tail, 0 ≤ d z ∧ d z = a z - f z :=
    hd'.mono fun z hdom => split S.D _ S.c.quantum.le ψ hx z.2 z.1 hdom
  have hr' : Tendsto r e.order.tail (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hz (.of_forall hr) ?_
    filter_upwards [hs] with z h'
    linarith [h'.1,h'.2]
  refine ⟨hr',?_,?_⟩
  · simpa only [sub_zero, add_sub_cancel_left] using he.sub hr'
  · refine tendsto_const_nhds.squeeze' hz (hs.mono fun _ h' => h'.1) ?_
    filter_upwards [hs] with z h'
    linarith [hr z,h'.2]

theorem no_residual (h : Valid e) (hu : Unitary S e.order) (v : Trial S.F) :
    Tendsto (fun z => (S.D.emission z).residual v.ψ) e.order.tail (𝓝 0) := by
  obtain ⟨_,_,_,g⟩ := energetic h hu
  exact (g v.ψ (h.physical.setup.prepared v).1 v.unit).1

/-- The mass here is the coefficient read from the far-zone metric
at finite retarded time. No limit for that coefficient was assumed. -/
theorem mass_zero (h : Valid e) (hu : Unitary S e.order) (v : Trial S.F) :
    Tendsto (e.calibration.scene v).mass atTop (𝓝 0) := by
  have hg := no_residual h.first (h.order.mp hu) v
  exact (cutoff_then_time (f := fun z => (S.D.emission z).residual v.ψ)
    (g := (e.calibration.scene v).mass)
    (fun t ht => h.physical.residual_limit v ht)).mp hg

theorem energy_return (h : Valid e) (hu : Unitary S e.order) (v : Trial S.F) :
    Tendsto (S.energy v.ψ) atTop (𝓝 (S.mass v.ψ)) := by
  have he := (tendsto_const_nhds (x := S.mass v.ψ)).sub (mass_zero h hu v)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact sub_eq_of_eq_add' ((h.physical.ledger v).2 t ht).2.symm

/-- Nonvanishing residual mass in even one trial refutes recovery
for every admissible calibration of this setup. -/
theorem obstruction (h : Valid e) (v : Trial S.F)
    (hm : ¬ Tendsto (e.calibration.scene v).mass atTop (𝓝 0)) :
    Failure S ∧ ¬ Recovery S := by
  have hf : Failure S := ⟨e,h,fun hu => hm (mass_zero h hu v)⟩
  exact ⟨hf,fun hr => exclusive hr hf⟩

end
end FromAxioms.EvaporationMass

/-!
## Identifying the incoming matter

An input distinction must be present in observables of the incoming
fields in the original asymptotic end. Use only the specified field
and gravitational probes. The observation can depend on the two input
states and the distance, but is fixed before removing the cutoff. It
must retain a nonzero signal as the source is taken into the past.

This condition refers to the incident comparison and no outgoing
data. The incoming wave-operator estimate transfers it to the true
microscopic histories.
-/

namespace FromAxioms.EvaporationInput
open Filter EvaporationDynamics EvaporationReadout EvaporationOrder EvaporationField
open EvaporationGeometry EvaporationIncoming EvaporationCollapse
open scoped Topology InnerProductSpace
noncomputable section

/-- Finite complex polynomials in the local probes and their adjoints.
Real and imaginary parts of an expectation can be tested separately.
There is no primitive that reads an arbitrary label of the input. -/
inductive Test
  | identity
  | weyl (f : Field)
  | metric (y : Spatial) (i j : Axis)
  | stress (y : Spatial) (i j : Axis)
  | add (a b : Test)
  | mul (a b : Test)
  | scale (c : ℂ) (a : Test)
  | adjoint (a : Test)

/-- A look-back time s places the detector outside the coordinate
sphere of radius s/2. Spacetime smearings have temporal extent less
than s/2 about the observation time. -/
def exterior (s : ℝ) (x : Spatial) : Prop := (s/2) ^ 2 < ∑ i, x i ^ 2

def Test.Far (s : ℝ) : Test → Prop
  | .identity => True
  | .weyl f => HasCompactSupport f.val ∧
      ∀ p ∈ tsupport f.val, |p 0| < s / 2 ∧ exterior s (space p)
  | .metric y _ _ | .stress y _ _ => exterior s y
  | .add a b | .mul a b => Test.Far s a ∧ Test.Far s b
  | .scale _ a | .adjoint a => Test.Far s a

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K] {J : ℕ → Type} [∀ n, Fintype (J n)]

def Test.operator (O : Probes K J) (n : ℕ) : Test → Total K (J n) →L[ℂ] Total K (J n)
  | .identity => 1
  | .weyl f => (O.weyl n f).toContinuousLinearEquiv.toContinuousLinearMap
  | .metric y i j => O.metric n y i j
  | .stress y i j => O.stress n y i j
  | .add a b => Test.operator O n a + Test.operator O n b
  | .mul a b => Test.operator O n a ∘L Test.operator O n b
  | .scale c a => c • Test.operator O n a
  | .adjoint a => (Test.operator O n a).adjoint

abbrev Past (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (J : ℕ → Type) [∀ n, Fintype (J n)] :=
  ∀ z : Sample, H →ₗᵢ[ℂ] Total K (J z.1)

def mean (O : Probes K J) (P : Past H K J) (a : Test) (ψ : H) (z : Sample) :=
  ⟪P z ψ,a.operator O z.1 (P z ψ)⟫_ℂ

/-- Two distinct incident rays can be distinguished by a fixed
positive margin at arbitrarily early cuts. Each observation has norm
at most one on a tail of the regulator. -/
def Separates (O : Probes K J) (P : Past H K J) : Prop :=
  ∀ ψ χ, ‖ψ‖ = 1 → ‖χ‖ = 1 → (¬ ∃ c : ℂ, χ = c • ψ) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in atTop, ∃ a : Test, a.Far s ∧
      ∀ᶠ n : ℕ in atTop, ‖Test.operator O n a‖ ≤ 1 ∧
        δ ≤ dist (mean O P a ψ (n,s)) (mean O P a χ (n,s))

variable (S : Setup H K J)

/-- Read the independently specified incident state at the earlier cut. -/
def incident : Past H K J := fun z =>
  (S.injection z.1).comp (S.D.incoming.flow.U (-z.2)).toLinearIsometry

/-- Read the same cut by evolving the prepared state backwards. -/
def actual : Past H K J := fun z => S.D.history z.1 (-z.2)

def Visible := Separates S.O (incident S)

private theorem stable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {M : E →L[ℂ] E} (hm : ‖M‖ ≤ 1) :
    dist ⟪x,M x⟫_ℂ ⟪y,M y⟫_ℂ ≤ 2 * ‖x-y‖ := by
  have hu (z : E) : ‖M z‖ ≤ ‖z‖ :=
    (M.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_eq (one_mul _))
  have he : ⟪x,M x⟫_ℂ - ⟪y,M y⟫_ℂ = ⟪x-y,M x⟫_ℂ + ⟪y,M (x-y)⟫_ℂ := by
    rw [map_sub,inner_sub_right,inner_sub_left]
    abel
  rw [dist_eq_norm,he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left ((hu x).trans_eq hx) (norm_nonneg _)).trans_eq (mul_one _)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [hy,one_mul]
    exact hu _

variable {S}

omit [CompleteSpace H] in
theorem transfers {P Q : Past H K J} {O : Probes K J}
    (he : ∀ x, Tendsto (fun z => ‖P z x - Q z x‖) Procedure.cutoffFirst.tail (𝓝 0))
    (h : Separates O P) : Separates O Q := by
  intro ψ χ hx hy hne
  obtain ⟨δ,hδ,hd⟩ := h ψ χ hx hy hne
  have hs := ((he ψ).add (he χ)).const_mul 2
  rw [add_zero,mul_zero] at hs
  have ht := hs.eventually (gt_mem_nhds (half_pos hδ))
  rw [Procedure.tail,eventually_map,eventually_curry_iff] at ht
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [hd,ht] with s h₁ h₂
  obtain ⟨a,ha,hp⟩ := h₁
  refine ⟨a,ha,?_⟩
  filter_upwards [hp,h₂] with n hn hm
  let z : Sample := (n,s)
  have hb (x : H) (hu : ‖x‖ = 1) :
      dist (mean O P a x z) (mean O Q a x z) ≤ 2 * ‖P z x - Q z x‖ :=
    stable (((P z).norm_map x).trans hu) (((Q z).norm_map x).trans hu) hn.1
  have hpq := dist_triangle (mean O P a ψ z) (mean O Q a ψ z) (mean O P a χ z)
  have hqq := dist_triangle (mean O Q a ψ z) (mean O Q a χ z) (mean O P a χ z)
  rw [dist_comm (mean O Q a χ z) (mean O P a χ z)] at hqq
  change 2 * (‖P z ψ - Q z ψ‖ + ‖P z χ - Q z χ‖) < δ/2 at hm
  refine ⟨hn.1,?_⟩
  linarith only [hpq,hqq,hm,hn.2,hb ψ hx,hb χ hy]

theorem agrees (h : Incoming S.D S.injection S.D.prepare) (ψ : H) :
    Tendsto (fun z => ‖actual S z ψ - incident S z ψ‖) Procedure.cutoffFirst.tail (𝓝 0) := by
  refine (h.limit ψ).congr' (.of_forall fun z => ?_)
  let U := (S.D.total z.1).flow
  let x := S.injection z.1 (S.D.incoming.flow.U (-z.2) ψ)
  change ‖S.D.prepare z.1 ψ - U.U z.2 x‖ = ‖U.U (-z.2) (S.D.prepare z.1 ψ) - x‖
  rw [← (U.U (-z.2)).norm_map (S.D.prepare z.1 ψ - U.U z.2 x),map_sub,← U.add,
    neg_add_cancel,U.zero]

theorem visible_iff (h : Incoming S.D S.injection S.D.prepare) :
    Visible S ↔ Separates S.O (actual S) := by
  refine ⟨transfers ?_,transfers (agrees h)⟩
  intro ψ
  exact (agrees h ψ).congr' (.of_forall fun _ => norm_sub_rev _ _)

end
end FromAxioms.EvaporationInput
