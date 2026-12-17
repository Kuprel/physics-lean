import FromAxioms.EvaporationAccounting

/-!
# The black-hole evaporation question and its physical tests

The incident wave comparison and a rank-one limiting channel allow
at most one common energy shift. Under the energy-tail tests it equals
the late Bondi mass, the same for all trials. This gives an alternative
to a one-sided clock test. Neither a physical realization nor an answer
to the open question is an assumption of these reductions.
-/

namespace FromAxioms.EvaporationOffset
open Filter EvaporationDynamics EvaporationAccounting EvaporationCollapse EvaporationOrder
open EvaporationEndpoint EvaporationTests EvaporationProblem EvaporationIncoming
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

section Unbounded
variable (A : Hamiltonian H) (B : Hamiltonian K) (V : H →ₗᵢ[ℂ] K)

/-- A two-sided time shift of a rank-one kernel. The one-sided
intertwining identity is deliberately absent. -/
def Covariant : Prop :=
  ∀ (t : ℝ) (ψ χ : H) (x y : K),
    ⟪B.flow.U t x,V (A.flow.U t ψ)⟫_ℂ * ⟪V (A.flow.U t χ),B.flow.U t y⟫_ℂ =
      ⟪x,V ψ⟫_ℂ * ⟪V χ,y⟫_ℂ

omit [CompleteSpace K] in
private theorem derivative {ψ u : H} (h : A.Acts ψ u) :
    HasDerivAt (fun t => V (A.flow.U t ψ)) (-Complex.I • V u) 0 := by
  let W := V.toContinuousLinearMap.restrictScalars ℝ
  have ht := W.hasFDerivAt.comp_hasDerivAt 0 ((A.acts_iff _ _).mp h)
  change HasDerivAt (fun t => V (A.flow.U t ψ)) (V (-Complex.I • u)) 0 at ht
  rwa [map_smul] at ht

/-- Covariance supplies one common differentiable scalar for *all*
inputs. Differentiability follows by picking a test in the dense
outgoing domain. At this stage V a need not belong to that domain. -/
theorem phase (hc : Covariant A B V) {a u : H} (ha : A.Acts a u) (hn : ‖a‖ = 1) :
    ∃ (c : ℝ → ℂ) (d : ℂ), c 0 = 1 ∧ HasDerivAt c d 0 ∧
      ∀ ψ t, B.flow.U t (V ψ) = c t • V (A.flow.U t ψ) := by
  have hex : ∃ y ∈ B.frequency.domain, ⟪V a,y⟫_ℂ ≠ 0 := by
    by_contra! hz
    have he : V a = 0 := B.selfAdjoint.dense_domain.eq_of_inner_left ℂ
      fun y hy => (hz y hy).trans (inner_zero_left _).symm
    have hne := V.norm_map a
    rw [he, norm_zero, hn] at hne
    exact zero_ne_one hne
  obtain ⟨y,hy,hnz⟩ := hex
  let c (t : ℝ) := ⟪V (A.flow.U t a),B.flow.U t y⟫_ℂ / ⟪V a,y⟫_ℂ
  have hd := ((derivative A V ha).inner ℂ ((B.acts_iff y (B.frequency ⟨_,hy⟩)).mp
    ⟨hy,rfl⟩)).div_const ⟪V a,y⟫_ℂ
  refine ⟨c,_,?_,hd,?_⟩
  · simp only [c,A.flow.zero,B.flow.zero,div_self hnz]
  · intro ψ t
    apply ext_inner_left ℂ
    intro z
    obtain ⟨x,rfl⟩ := (B.flow.U t).surjective z
    rw [LinearIsometryEquiv.inner_map_map,inner_smul_right]
    dsimp only [c]
    rw [mul_comm,← mul_div_assoc,
      hc t ψ a x y,mul_div_cancel_right₀ _ hnz]

private theorem real_expectation {x u : H} (h : A.Acts x u) :
    (⟪x,u⟫_ℂ).im = 0 := by
  have he := congrArg Complex.im ((inner_conj_symm u x).trans (EvaporationMass.symmetric A h h))
  rw [Complex.conj_im] at he
  linarith

/-- Domain transport survives a projective phase. Its energy shift
is a single real number, even for unbounded generators. -/
theorem shift (hc : Covariant A B V) {a u : H} (ha : A.Acts a u) (hn : ‖a‖ = 1) :
    ∃ δ : ℝ, ∀ ψ w, A.Acts ψ w → B.Acts (V ψ) (V w - (δ : ℂ) • V ψ) := by
  obtain ⟨c,d,hc₀,hd,he⟩ := phase A B V hc ha hn
  let r := Complex.I * d
  have ht (ψ w : H) (h : A.Acts ψ w) : B.Acts (V ψ) (V w + r • V ψ) := by
    rw [B.acts_iff]
    have hh := hd.smul (derivative A V h)
    rw [hc₀,one_smul,A.flow.zero] at hh
    have eq : (fun t => B.flow.U t (V ψ)) = c • (fun t => V (A.flow.U t ψ)) :=
      funext (he ψ)
    rw [eq,smul_add,smul_smul,show -Complex.I * r = d by
      rw [show r = Complex.I * d by rfl,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]]
    exact hh
  have hi : r.im = 0 := by
    have hr := real_expectation B (ht a u ha)
    rw [inner_add_right,inner_smul_right,V.inner_map_map,V.inner_map_map,
      inner_self_eq_norm_sq_to_K,hn,RCLike.ofReal_one,one_pow,mul_one,
      Complex.add_im,real_expectation A ha,zero_add] at hr
    exact hr
  have hr : (r.re : ℂ) = r := Complex.ext rfl hi.symm
  refine ⟨-r.re, ?_⟩
  intro ψ w h
  rw [Complex.ofReal_neg,hr,neg_smul,sub_neg_eq_add]
  exact ht ψ w h

theorem energy_difference (ℏ δ : ℝ) {ψ w : H} (h : A.Acts ψ w)
    (g : B.Acts (V ψ) (V w - (δ : ℂ) • V ψ)) :
    A.energy ℏ ψ - B.energy ℏ (V ψ) = ℏ * δ * ‖ψ‖ ^ 2 := by
  rw [A.energy_eq ℏ h,B.energy_eq ℏ g,inner_sub_right,inner_smul_right,
    V.inner_map_map,V.inner_map_map,inner_self_eq_norm_sq_to_K]
  simp [pow_two,Complex.mul_re]
  ring

end Unbounded

open EvaporationScattering EvaporationRecords EvaporationVerdict

variable {S : Setup H K J} {e : Evidence S}

/-- Purity and incoming covariance determine an isometry and the
*same* additive frequency offset on the entire input domain. -/
theorem with_offset (h : Valid e) {a : H} (ha : a ≠ 0)
    (hp : QubitWindows Procedure.cutoffFirst.tail S.D.emission e.basis a) :
    ∃ (V : H →ₗᵢ[ℂ] K) (δ : ℝ),
      (∀ ψ χ x y, late S.D ψ χ x y = ⟪x,V ψ⟫_ℂ * ⟪V χ,y⟫_ℂ) ∧
      ∀ ψ w, S.D.incoming.Acts ψ w → S.D.outgoing.Acts (V ψ) (V w - (δ : ℂ) • V ψ) := by
  let _ := h.physical.setup.nontrivial
  have ht := h.limits.tracked_first
  have hf := matrix S.D.emission ht.matrix_cauchy
  have hc := channel_of_limit _ hf (.of_forall fun z => (S.D.emission z).radiation_channel)
    (fun ψ χ y => ⟨‖ψ‖ * (‖χ‖ * ‖y‖), .of_forall fun z x =>
      (S.D.emission z).radiation_bound ψ χ x y⟩)
  have hm := minors_of_common hf (Purity.common e.basis hf ha ((qubit_iff e.basis hf a).mp hp))
  obtain ⟨V,hV⟩ := factor e.basis (late S.D) hc ht.trace hm
  have hv : Covariant S.D.incoming S.D.outgoing V := by
    intro t ψ χ x y
    rw [← hV, ← hV]
    exact h.physical.setup.past.covariance ht.matrix_cauchy t ψ χ x y
  obtain ⟨v,_⟩ := h.physical.setup.pairs 0
  have hd := h.physical.setup.domain v
  obtain ⟨δ,hδ⟩ := shift _ _ V hv (a := v.ψ)
    (u := S.D.incoming.frequency ⟨_,hd⟩) ⟨hd,rfl⟩ v.unit
  exact ⟨V,δ,hV,hδ⟩

/-- Under the purity test, every normalized state in the incoming
domain leaves the same residual energy. In particular all trial
geometries have the same late Bondi mass. No remnant or one-sided
clock assumption is used. -/
theorem common_mass (h : Valid e) (hc : EnergyTight S) {a : H} (ha : a ≠ 0)
    (hp : QubitWindows Procedure.cutoffFirst.tail S.D.emission e.basis a) :
    ∃ (V : H →ₗᵢ[ℂ] K) (δ : ℝ),
      (∀ ψ χ x y, late S.D ψ χ x y = ⟪x,V ψ⟫_ℂ * ⟪V χ,y⟫_ℂ) ∧
      (∀ ψ w, S.D.incoming.Acts ψ w → S.D.outgoing.Acts (V ψ) (V w - (δ : ℂ) • V ψ)) ∧
      (∀ ψ ∈ S.D.incoming.frequency.domain, ‖ψ‖ = 1 →
        hidden S Procedure.cutoffFirst.tail id ψ = S.c.hbar * δ) ∧
      0 ≤ δ ∧ ∀ v, Tendsto (e.calibration.scene v).mass atTop (𝓝 (S.c.hbar * δ)) := by
  obtain ⟨V,δ,hV,hδ⟩ := with_offset h ha hp
  have hh (ψ : H) (hd : ψ ∈ S.D.incoming.frequency.domain) (hn : ‖ψ‖ = 1) :
      hidden S Procedure.cutoffFirst.tail id ψ = S.c.hbar * δ := by
    let w := S.D.incoming.frequency ⟨ψ,hd⟩
    have hi : S.D.incoming.Acts ψ w := ⟨hd,rfl⟩
    have ho := hδ ψ w hi
    have hl := hc.final h hd
    have hbal := hl.balance
    rw [hl.pure_output ho ((V.norm_map _).trans hn) (hV ψ ψ)] at hbal
    have hdif := energy_difference _ _ V S.c.hbar δ hi ho
    rw [hn,one_pow,mul_one] at hdif
    exact (eq_sub_of_add_eq hbal).trans hdif
  refine ⟨V,δ,hV,hδ,hh,?_,?_⟩
  · obtain ⟨v,_⟩ := h.physical.setup.pairs 0
    have hd := h.physical.setup.domain v
    have hn := (hc.final h hd).nonnegative.1
    rw [hh _ hd v.unit] at hn
    exact nonneg_of_mul_nonneg_right hn S.c.quantum
  · intro v
    rw [← hh v.ψ (h.physical.setup.domain v) v.unit]
    exact (hc.bondi h v).1

/-- One zero late Bondi mass suffices to settle the clock after
purity. It does not rule out a localized zero-energy remnant. -/
theorem one_mass (h : Valid e) (hc : EnergyTight S) {a : H} (ha : a ≠ 0) (v : Trial S.F) :
    Unitary S e.order ↔
      NoRemnant Procedure.cutoffFirst.tail S.D.emission ∧
      QubitWindows Procedure.cutoffFirst.tail S.D.emission e.basis a ∧
      Tendsto (e.calibration.scene v).mass atTop (𝓝 0) := by
  let _ := h.physical.setup.nontrivial
  constructor
  · intro hu
    obtain ⟨hr,hp,_⟩ := (h.first.positive a ha).mp (h.order.mp hu)
    exact ⟨hr,hp,EvaporationMass.mass_zero h hu v⟩
  · rintro ⟨hr,hp,hz⟩
    obtain ⟨V,δ,hV,hδ,_,_,hl⟩ := common_mass h hc ha hp
    have he := tendsto_nhds_unique (hl v) hz
    have hd : δ = 0 := (mul_eq_zero.mp he).resolve_left S.c.quantum.ne'
    simp only [hd,Complex.ofReal_zero,zero_smul,sub_zero] at hδ
    have hi : ∀ t ψ, V (S.D.incoming.flow.U t ψ) = S.D.outgoing.flow.U t (V ψ) := by
      apply (EvaporationEnergy.intertwines _ _ V).mpr
      intro ψ x
      exact EvaporationMass.symmetric _ ⟨x.property,rfl⟩ (hδ _ _ ⟨ψ.property,rfl⟩)
    have ht := h.limits.tracked_first
    exact h.order.mpr ((endpoint _ _ ht).mpr ⟨fun ψ hψ =>
      tendsto_nhds_unique (ht.remnant_limit ψ hψ) (hr ψ hψ), V, hi, hV⟩)

open EvaporationDeficit

/-- Different endpoint masses force a reference-qubit purity deficit,
even without testing the clock or the localized-object detector.
The deficit has a fixed second arm and persists in every window. -/
theorem mass_difference (h : Valid e) (hc : EnergyTight S) {v w : Trial S.F}
    {m n : ℝ} (hv : Tendsto (e.calibration.scene v).mass atTop (𝓝 m))
    (hw : Tendsto (e.calibration.scene w).mass atTop (𝓝 n)) (hm : m ≠ n)
    {a : H} (ha : a ≠ 0) :
    Shortfall e.basis Procedure.cutoffFirst.tail S.D.emission a := by
  apply (shortfall_iff h.limits.tracked_first a).mpr
  intro hp
  obtain ⟨_,_,_,_,_,_,hl⟩ := common_mass h hc ha hp
  exact hm ((tendsto_nhds_unique hv (hl v)).trans (tendsto_nhds_unique (hl w) hw))

private theorem apart_zero {α : Type} {L : Filter α} [L.NeBot] {f : α → ℝ} {x : ℝ}
    (ht : Tendsto f L (𝓝 x)) :
    (¬ Tendsto f L (𝓝 0)) ↔ Apart L f (fun _ => 0) := by
  rw [apart_iff ht tendsto_const_nhds]
  exact not_congr ⟨tendsto_nhds_unique ht,fun he => he ▸ ht⟩

/-- A direct disjunction of persistent discrepancies, at any chosen
nonzero anchor and any chosen collapse trial. -/
theorem negative (h : Valid e) (hc : EnergyTight S) {a : H} (ha : a ≠ 0) (v : Trial S.F) :
    ¬ Unitary S e.order ↔
      (∃ ψ, ‖ψ‖ = 1 ∧ Apart Procedure.cutoffFirst.tail
        (fun z => (S.D.emission z).remnant ψ) (fun _ => 0)) ∨
      Shortfall e.basis Procedure.cutoffFirst.tail S.D.emission a ∨
      Apart atTop (e.calibration.scene v).mass (fun _ => 0) := by
  rw [one_mass h hc ha v,not_and_or,not_and_or,shortfall_iff h.limits.tracked_first,
    apart_zero (hc.bondi h v).1]
  simp only [NoRemnant,not_forall,exists_prop]
  refine or_congr (exists_congr fun ψ => and_congr_right fun hu => ?_) Iff.rfl
  exact apart_zero (h.limits.tracked_first.remnant_limit ψ hu)

end
end FromAxioms.EvaporationOffset

/-!
## Open targets with input and energy tests

The evaporation and counterexample statements use the same incoming
tests and control of the high-energy tails. An input distinction which
was never observable in the incident matter cannot serve as an
example of lost collapse information.
-/

namespace FromAxioms.EvaporationQuestion
open EvaporationProblem EvaporationInput EvaporationCollapse EvaporationOrder
open Filter EvaporationTests EvaporationIncoming EvaporationAccounting
open scoped Topology

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

def Ready (S : Setup H K J) : Prop := Visible S ∧ EnergyTight S ∧ Qualified S

def Positive (S : Setup H K J) : Prop := Visible S ∧ EnergyTight S ∧ Recovery S

def Negative (S : Setup H K J) : Prop := Visible S ∧ EnergyTight S ∧ Failure S

variable {S : Setup H K J}

theorem positive_tests : Positive S ↔ Visible S ∧ EnergyTight S ∧ PositiveTests S :=
  and_congr_right fun _ => and_congr_right fun _ => EvaporationProblem.positive_tests

theorem negative_tests : Negative S ↔ Visible S ∧ EnergyTight S ∧ NegativeTests S :=
  and_congr_right fun _ => and_congr_right fun _ => EvaporationProblem.negative_tests

theorem fixed_positive : Positive S ↔ Ready S ∧ Unitary S Procedure.cutoffFirst := by
  simp only [Positive,recovery_fixed,Ready,and_assoc]

theorem fixed_negative : Negative S ↔ Ready S ∧ ¬ Unitary S Procedure.cutoffFirst := by
  simp only [Negative,failure_fixed,Ready,and_assoc]

theorem exclusive (hp : Positive S) (hn : Negative S) : False :=
  EvaporationProblem.exclusive hp.2.2 hn.2.2

theorem answers : Ready S ↔ Positive S ∨ Negative S := by
  simp only [Ready,verdict,and_or_left,Positive,Negative]

/-- All input checks may instead be run in the actual past histories.
The other terms involve only the cutoff and the post-collapse dynamics. -/
theorem one_clock {a : H} (ha : a ≠ 0) :
    Positive S ↔ Separates S.O (actual S) ∧ EnergyTight S ∧ (∃ C : Comparison S, C.Physical) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℂ K),
        FirstStage (I := J) b .cutoffFirst S.D.emission ∧
        KernelCauchy Procedure.cutoffFirst.tail S.D.emission ∧
        NoRemnant Procedure.cutoffFirst.tail S.D.emission ∧
        QubitWindows Procedure.cutoffFirst.tail S.D.emission b a ∧
        ∃ x, Clock S.D a x := by
  rw [Positive,EvaporationProblem.one_clock ha]
  constructor
  · rintro ⟨hv,ht,⟨C,hc⟩,hs⟩
    exact ⟨(visible_iff hc.setup.past).mp hv,ht,⟨C,hc⟩,hs⟩
  · rintro ⟨hv,ht,⟨C,hc⟩,hs⟩
    exact ⟨(visible_iff hc.setup.past).mpr hv,ht,⟨C,hc⟩,hs⟩

/-- A version needing no direct generator or clock test. Choose any
nonzero anchor and any one trial before examining the endpoint. -/
theorem one_mass {a : H} (ha : a ≠ 0) (v : Trial S.F) :
    Positive S ↔ Visible S ∧ EnergyTight S ∧
      ∃ (C : Comparison S) (ι : Type) (b : HilbertBasis ι ℂ K), C.Physical ∧
        FirstStage (I := J) b .cutoffFirst S.D.emission ∧
        KernelCauchy Procedure.cutoffFirst.tail S.D.emission ∧
        NoRemnant Procedure.cutoffFirst.tail S.D.emission ∧
        QubitWindows Procedure.cutoffFirst.tail S.D.emission b a ∧
        Tendsto (C.scene v).mass atTop (𝓝 0) := by
  constructor
  · rintro ⟨hi,hc,e,h,hu⟩
    exact ⟨hi,hc,e.calibration,e.modes,e.basis,h.physical,h.limits.continuum,
      h.limits.tracked_first.matrix_cauchy,(EvaporationOffset.one_mass h hc ha v).mp hu⟩
  · rintro ⟨hi,hc,C,ι,b,h,hf,hk,hr,hp,hm⟩
    have ht : Tracked b Procedure.cutoffFirst.tail S.D.emission :=
      ⟨hk,fun ψ hu => (hr ψ hu).cauchy_map,trace_of_qubit b hk hp⟩
    let e : Evidence S := ⟨C,.cutoffFirst,ι,b⟩
    have hv : Valid e := ⟨h,certify_first hf ht,accounted_first h⟩
    exact ⟨hi,hc,e,hv,(EvaporationOffset.one_mass hv hc ha v).mpr ⟨hr,hp,hm⟩⟩

/-- The same physical input tests and a persistent discrepancy are
necessary and sufficient for a counterexample. -/
theorem obstruction {e : Evidence S} (h : Valid e) (hi : Visible S) (hc : EnergyTight S)
    {a : H} (ha : a ≠ 0) (v : Trial S.F) :
    Negative S ↔
      (∃ ψ, ‖ψ‖ = 1 ∧ EvaporationVerdict.Apart Procedure.cutoffFirst.tail
        (fun z => (S.D.emission z).remnant ψ) (fun _ => 0)) ∨
      EvaporationDeficit.Shortfall e.basis Procedure.cutoffFirst.tail S.D.emission a ∨
      EvaporationVerdict.Apart atTop (e.calibration.scene v).mass (fun _ => 0) := by
  rw [fixed_negative,and_iff_right (show Ready S from ⟨hi,hc,e,h⟩),← h.order]
  exact EvaporationOffset.negative h hc ha v

/-- The statements below quantify over the entire experiment, including
the spaces, dynamics and instruments. Forced includes existence. -/
def Realizable : Prop := ∃ E : Experiment, Ready E.setup

def Possible : Prop := ∃ E : Experiment, Positive E.setup

def Countermodel : Prop := ∃ E : Experiment, Negative E.setup

def Forced : Prop := Realizable ∧ ∀ E : Experiment, Ready E.setup → Positive E.setup

theorem realizable_iff : Realizable ↔ Possible ∨ Countermodel := by
  simp only [Realizable,Possible,Countermodel,answers,exists_or]

theorem forced_iff : Forced ↔ Possible ∧ ¬ Countermodel := by
  constructor
  · rintro ⟨⟨E,he⟩,h⟩
    refine ⟨⟨E,h E he⟩,?_⟩
    rintro ⟨F,hf⟩
    exact exclusive (h F (answers.mpr (.inr hf))) hf
  · rintro ⟨⟨E,he⟩,hn⟩
    refine ⟨⟨E,answers.mpr (.inl he)⟩,?_⟩
    intro F hf
    exact (answers.mp hf).resolve_right fun h => hn ⟨F,h⟩

theorem forced_tests :
    Forced ↔ (∃ E : Experiment, Visible E.setup ∧ EnergyTight E.setup ∧ PositiveTests E.setup) ∧
      ¬ ∃ E : Experiment, Visible E.setup ∧ EnergyTight E.setup ∧ NegativeTests E.setup := by
  simp only [forced_iff,Possible,Countermodel,positive_tests,negative_tests]

end FromAxioms.EvaporationQuestion
