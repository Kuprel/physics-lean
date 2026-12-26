import math.EvaporationTag
import math.EvaporationCollapse
import math.EvaporationQuestion

/-!
# The same preparations, clocks and measurements with an extra label

The new theory is fixed from the old one without using its comparison
evidence or a proposed endpoint. Each original experimental subspace
is available with either setting of the label. The endpoint test still
allows all superpositions between them.
-/

namespace Theory.EvaporationTag
open Filter EvaporationCopies EvaporationOperators EvaporationDynamics EvaporationReadout
open EvaporationCollapse EvaporationRadiation EvaporationField EvaporationMatching
open EvaporationGeometry EvaporationOrder EvaporationRecords
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def setting (k : ℕ) : Bool := decide (k % 2 = 1)

def family (F : Family H) : Family (Both H) where
  shell k := (F.shell (k / 2)).map (put (setting k)).toLinearMap
  tolerance k := F.tolerance (k / 2)
  fraction := F.fraction

private theorem setting_surjective (j : ℕ) (b : Bool) :
    ∃ k, k / 2 = j ∧ setting k = b := by
  cases b
  · exact ⟨2*j,by omega, by simp [setting]⟩
  · exact ⟨2*j+1,by omega, by simp [setting,Nat.add_mod]⟩

variable {F : Family H}

def trial (v : Trial F) (k : ℕ) (hk : k / 2 = v.k) : Trial (family F) where
  k := k
  ψ := put (setting k) v.ψ
  inside := ⟨v.ψ, by rw [hk]; exact v.inside, rfl⟩
  unit := ((put _).norm_map _).trans v.unit

private theorem underlying (v : Trial (family F)) :
    ∃ w : Trial F, w.k = v.k / 2 ∧ v.ψ = put (setting v.k) w.ψ := by
  obtain ⟨ψ,hψ,he⟩ := v.inside
  change put (setting v.k) ψ = v.ψ at he
  have hu : ‖ψ‖ = 1 := ((put (setting v.k)).norm_map ψ).symm.trans (by rw [he,v.unit])
  exact ⟨⟨v.k / 2,ψ,hψ,hu⟩,rfl,he.symm⟩

def original (v : Trial (family F)) : Trial F := (underlying v).choose

theorem original_k (v : Trial (family F)) : (original v).k = v.k / 2 :=
  (underlying v).choose_spec.1

theorem original_ψ (v : Trial (family F)) : v.ψ = put (setting v.k) (original v).ψ :=
  (underlying v).choose_spec.2

theorem prepared_component (ψ : Both H) (h : ψ ∈ (family F).preparations) (b : Bool) :
    ψ b ∈ F.preparations := by
  let P : Both H →L[ℂ] H := PiLp.proj 2 (fun _ : Bool => H) b
  have hle : (family F).preparations ≤ F.preparations.comap P.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun k => ?_)
      ((Submodule.isClosed_topologicalClosure (⨆ k, F.shell k)).preimage P.continuous)
    rintro _ ⟨x,hx,rfl⟩
    change put (setting k) x b ∈ F.preparations
    by_cases hb : b = setting k
    · rw [hb,put_eq]
      exact Submodule.le_topologicalClosure _ ((le_iSup F.shell (k / 2)) hx)
    · rw [put_ne hb]
      exact F.preparations.zero_mem
  exact hle h

variable [CompleteSpace H] [CompleteSpace K] {J : ℕ → Type} [∀ n, Fintype (J n)]

def probes (O : Probes K J) : Probes K (Labels J) where
  metric n y i j := duplicate (view K (J n)) (O.metric n y i j)
  stress n y i j := duplicate (view K (J n)) (O.stress n y i j)
  realMetric n y i j := duplicate_real _ (O.realMetric n y i j)
  realStress n y i j := duplicate_real _ (O.realStress n y i j)
  weyl n f := action (view K (J n)) (O.weyl n f)

def counters (O : Counters K J) : Counters K (Labels J) where
  outgoing := O.outgoing
  incoming n q u r ω i := duplicate (view K (J n)) (O.incoming n q u r ω i)
  resolving := O.resolving
  late := O.late

def inventory (R : Inventory K J) : Inventory K (Labels J) where
  localized n := duplicate (view K (J n)) (R.localized n)
  residual n := duplicate (view K (J n)) (R.residual n)

/-- Use the original charge operators on both components, including
their action outside the prepared sector. -/
def charges (C : Charges K J) : Charges K (Labels J) where
  op n j := Stone.generator
    (copyFlow (view K (J n)) (StoneConverse.evolutionOf (C.real n j)))
  real _ _ := Stone.self_adjoint _

def experiment (S : Setup H K J) : Setup (Both H) K (Labels J) where
  c := S.c
  D := theory S.D
  injection := incidentMap S.injection
  F := family S.F
  P := S.P
  O := probes S.O
  counters := counters S.counters
  charges := charges S.charges
  inventory := inventory S.inventory

variable {S : Setup H K J}

theorem mass (h : S.Admissible) (v : Trial (experiment S).F) :
    (experiment S).mass v.ψ = S.mass (original v).ψ := by
  rw [original_ψ v]
  exact input_energy_put S.D.incoming _ _ _ (h.domain _)

theorem dense (h : S.Admissible) :
    (Submodule.span ℂ {x | ∃ (t : ℝ) (v : Trial (experiment S).F),
      x = (experiment S).D.incoming.flow.U t v.ψ}).topologicalClosure = ⊤ := by
  let Y := Submodule.span ℂ {x | ∃ (t : ℝ) (v : Trial (experiment S).F),
    x = (experiment S).D.incoming.flow.U t v.ψ}
  have hone (b : Bool) (x : H) : put b x ∈ Y.topologicalClosure := by
    suffices ⊤ ≤ Y.topologicalClosure.comap (put b).toLinearMap from
      this (show x ∈ (⊤ : Submodule ℂ H) from Submodule.mem_top)
    rw [← h.dense]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Y.isClosed_topologicalClosure.preimage (put b).continuous)
    rintro _ ⟨t,v,rfl⟩
    obtain ⟨k,hk,hb⟩ := setting_surjective v.k b
    apply Y.le_topologicalClosure
    refine Submodule.subset_span (show put b (S.D.incoming.flow.U t v.ψ) ∈
      {x | ∃ (t : ℝ) (v : Trial (experiment S).F),
      x = (experiment S).D.incoming.flow.U t v.ψ} from ?_)
    refine ⟨t,trial v k hk,?_⟩
    change _ = (input S.D.incoming).flow.U t (put (setting k) v.ψ)
    rw [input_put,hb]
  apply top_unique
  intro x _
  change x ∈ Y.topologicalClosure
  exact (rebuild x) ▸ Y.topologicalClosure.add_mem (hone true (x true)) (hone false (x false))

private theorem fixed {A : H →ₗ.[ℂ] H} (ha : IsSelfAdjoint A) (x : H)
    (hx : ∃ h : x ∈ A.domain, A ⟨x,h⟩ = 0) (t : ℝ) :
    (StoneConverse.evolutionOf ha).U t x = x := by
  let U := StoneConverse.evolutionOf ha
  rw [← StoneConverse.generates ha] at hx
  obtain ⟨h,he⟩ := hx
  have hd (s : ℝ) : HasDerivAt (fun r => U.U r x) 0 s := by
    have ht := Stone.schrodinger U ⟨x,h⟩ s
    change Stone.generator U ⟨x,h⟩ = 0 at he
    rw [he, map_zero, smul_zero] at ht
    exact ht
  exact (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0).trans (U.zero x)

theorem neutral (h : S.Neutral) : (experiment S).Neutral := by
  intro n j ψ t
  let Q := view K (J n)
  let U := copyFlow Q (StoneConverse.evolutionOf (S.charges.real n j))
  let x := (theory S.D).history n t ψ
  have he (s : ℝ) : U.U s x = x := by
    apply Q.injective
    apply PiLp.ext
    intro b
    change Q (action Q ((StoneConverse.evolutionOf (S.charges.real n j)).U s) x) b = Q x b
    rw [action_apply]
    have eq : Q x b = S.D.history n t (ψ b) := history S.D n t ψ b
    rw [eq]
    exact fixed _ _ (h n j _ t) s
  have hd : HasDerivAt (fun s => U.U s x) 0 0 := by
    simp only [he]
    exact hasDerivAt_const _ _
  change ∃ h : x ∈ (Stone.generator U).domain, Stone.generator U ⟨x,h⟩ = 0
  exact ⟨hd.differentiableAt, by
    change Complex.I • deriv (fun s => U.U s x) 0 = 0
    rw [hd.deriv, smul_zero]⟩

set_option maxRecDepth 4000 in
theorem covariant (h : S.O.Covariant S.D) : (experiment S).O.Covariant (experiment S).D := by
  intro n t f g hfg x
  let Q := view K (J n)
  let A := twice Q (S.D.total n)
  apply Q.injective
  apply PiLp.ext
  intro b
  change Q (action Q (S.O.weyl n g) x) b =
    Q (A.flow.U (-t) (action Q (S.O.weyl n f) (A.flow.U t x))) b
  unfold A
  rw [action_apply, evolve, action_apply, evolve, h n t f g hfg]

theorem calibrated (h : S.Calibrated) : (experiment S).Calibrated := by
  classical
  intro n x
  let Q := view K (J n)
  let R := S.inventory
  let d := S.D.detector n
  have hl (b : Bool) (i : Option (J n)) :
      (experiment S).inventory.localized n x (index (J n) ⟨b,i⟩) =
        R.localized n (Q x b) i := by
    change Q (duplicate Q (R.localized n) x) b i = _
    rw [duplicate_apply]
  have hr (b : Bool) (i : Option (J n)) :
      (experiment S).inventory.residual n x (index (J n) ⟨b,i⟩) =
        R.residual n (Q x b) i := by
    change Q (duplicate Q (R.residual n) x) b i = _
    rw [duplicate_apply]
  have he (b : Bool) := h n (Q x b)
  refine ⟨(hl false none).trans (he false).1, (hr false none).trans (he false).2.1, ?_⟩
  rintro (j | (_ | j))
  · refine ⟨(hl false (some j)).trans ?_, (hr false (some j)).trans ?_⟩
    · have hi : Sum.inl j ∈ (detector d).localized ↔ j ∈ d.localized := Finset.inl_mem_disjSum
      refine ((he false).2.2 j).1.trans ?_
      split_ifs with ha hb
      · rfl
      · exact (hb (hi.mpr ha)).elim
      · exact (ha (hi.mp (by assumption))).elim
      · rfl
    · exact ((he false).2.2 j).2
  · refine ⟨(hl true none).trans ?_, (hr true none).trans ?_⟩
    · have hn : Sum.inr none ∉ (detector d).localized := by
        simp [detector,Finset.mem_map,occupied]
      exact (he true).1.trans (ite_eq_right hn).symm
    · change R.residual n (Q x true) none = ((0 : ℝ) : ℂ) • _
      rw [Complex.ofReal_zero,zero_smul]
      exact (he true).2.1
  · refine ⟨(hl true (some j)).trans ?_, (hr true (some j)).trans ?_⟩
    · have hi : Sum.inr (some j) ∈ (detector d).localized ↔ j ∈ d.localized := by
        simp [detector,occupied]
      refine ((he true).2.2 j).1.trans ?_
      split_ifs with ha hb
      · rfl
      · exact (hb (hi.mpr ha)).elim
      · exact (ha (hi.mp (by assumption))).elim
      · rfl
    · exact ((he true).2.2 j).2

variable (D : Theory H K J)

theorem energyAt_sum (A : Hamiltonian K) (ℏ : ℝ) (ψ : Both H) (t : ℝ) (n : ℕ) :
    energyAt (theory D) A ℏ ψ t n = ∑ b, energyAt D A ℏ (ψ b) t n := by
  unfold energyAt
  rw [sum_records]
  simp only [component]

theorem energyAt_put (A : Hamiltonian K) (ℏ : ℝ) (b : Bool) (ψ : H) (t : ℝ) (n : ℕ) :
    energyAt (theory D) A ℏ (put b ψ) t n = energyAt D A ℏ ψ t n := by
  rw [energyAt_sum, Finset.sum_eq_single b, put_eq]
  · intro i _ hi
    simp [put_ne hi, energyAt, energy_zero]
  · simp

theorem emitted_put (A : Hamiltonian K) (ℏ : ℝ) (b : Bool) (ψ : H) :
    emitted (theory D) A ℏ (put b ψ) = emitted D A ℏ ψ := by
  funext t
  unfold emitted
  simp only [show energyAt (theory D) A ℏ (put b ψ) t = energyAt D A ℏ ψ t from
    funext (energyAt_put D A ℏ b ψ t)]

theorem measurable {A : Hamiltonian K} {ℏ : ℝ} {ψ : Both H} {t : ℝ}
    (h : ∀ b, MeasurableEnergy D A ℏ (ψ b) t) :
    MeasurableEnergy (theory D) A ℏ ψ t := by
  constructor
  · filter_upwards [(h true).1,(h false).1] with n hp hq
    intro j
    obtain ⟨⟨b,i⟩,rfl⟩ := (index (J n)).surjective j
    rw [component]
    cases b
    · exact hq i
    · exact hp i
  · have ht := (read_energy D (h true)).add (read_energy D (h false))
    have he (n : ℕ) := energyAt_sum D A ℏ ψ t n
    simp only [Fintype.sum_bool] at he
    rw [funext he]
    exact ht.cauchy_map

theorem measurable_put {A : Hamiltonian K} {ℏ : ℝ} {ψ : H} {t : ℝ} (b : Bool)
    (h : MeasurableEnergy D A ℏ ψ t) : MeasurableEnergy (theory D) A ℏ (put b ψ) t := by
  apply measurable
  intro i
  by_cases hi : i = b
  · rwa [hi,put_eq]
  rw [put_ne hi]
  refine ⟨.of_forall fun n j => ?_,?_⟩
  · rw [map_zero]
    exact A.frequency.domain.zero_mem
  · have he : energyAt D A ℏ 0 t = fun _ => 0 := by
      funext n
      simp [energyAt,energy_zero]
    rw [he]
    exact tendsto_const_nhds.cauchy_map

variable {D}

theorem prepare (h : S.Admissible) (ψ : Both H)
    (hd : ψ ∈ (experiment S).D.incoming.frequency.domain) : (experiment S).Prepared ψ := by
  have hm := (input_domain S.D.incoming ψ).mp hd
  have hp (b) := h.prepare (ψ b) (hm b)
  have he : ∀ᶠ n in atTop, ∀ b, S.D.prepare n (ψ b) ∈ (S.D.total n).frequency.domain := by
    filter_upwards [(hp true).2.1,(hp false).2.1] with n ht hf b
    cases b <;> assumption
  refine ⟨hd,?_,?_⟩
  · filter_upwards [he] with n hn
    exact (domain (view K (J n)) (S.D.total n) (copyMap (S.D.prepare n) ψ)).mpr (by
      intro b
      rw [copyMap_apply]
      exact hn b)
  · have he' : (experiment S).mass ψ = ∑ b, S.mass (ψ b) :=
      input_energy S.D.incoming S.c.hbar ψ hm
    rw [he']
    refine (tendsto_finsetSum _ (fun b _ => (hp b).2.2)).congr' ?_
    filter_upwards [he] with n hn
    change _ = (twice (view K (J n)) (S.D.total n)).energy S.c.hbar (copyMap (S.D.prepare n) ψ)
    rw [energy _ _ _ (by intro b; rw [copyMap_apply]; exact hn b)]
    simp only [copyMap_apply]

theorem balance (h : S.Admissible) (ψ : Both H)
    (hd : ψ ∈ (experiment S).D.incoming.frequency.domain) (t : ℝ) (ht : 0 ≤ t) :
    (experiment S).EnergyBalance ψ t := by
  have hm := (input_domain S.D.incoming ψ).mp hd
  refine ⟨measurable S.D (fun b => (h.balance _ (hm b) t ht).1), ?_⟩
  have hmass : (experiment S).mass ψ = ∑ b, S.mass (ψ b) :=
    input_energy S.D.incoming S.c.hbar ψ hm
  obtain ⟨_,he,hp⟩ := prepare h ψ hd
  have htotal : Tendsto (fun n => ((experiment S).D.total n).energy (experiment S).c.hbar
      ((experiment S).D.history n t ψ)) atTop (𝓝 ((experiment S).mass ψ)) := by
    refine hp.congr' (he.mono fun n hn => ?_)
    exact (Hamiltonian.invariant _ _ _ hn).symm
  have hm' : Tendsto (fun n => (experiment S).measuredEnergy ψ (n,t)) atTop
      (𝓝 ((experiment S).mass ψ)) := by
    rw [hmass]
    refine (tendsto_finsetSum _ (fun b _ => h.detectors (hm b) ht)).congr' (.of_forall fun n => ?_)
    change _ = ((theory S.D).emission (n,t)).residual ψ +
      energyAt (theory S.D) S.D.outgoing S.c.hbar ψ t n
    rw [residual_sum,energyAt_sum,← Finset.sum_add_distrib]
    rfl
  simpa only [sub_self] using hm'.sub htotal

theorem empty (h : S.Admissible) :
    InitiallyEmpty (experiment S).D (experiment S).P (experiment S).F.preparations := by
  intro ψ hp
  have ht (b) := h.empty (ψ b) (prepared_component ψ hp b)
  simp only [Theory.outgoing_rank_one] at ht ⊢
  have hz := tendsto_finsetSum Finset.univ fun b _ => ht b
  have hn : (∑ b, (‖ψ b‖ : ℂ) ^ 2) = (‖ψ‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
  rw [hn] at hz
  change Tendsto (fun n => ((theory S.D).emission (n,0)).radiation ψ ψ S.P.vacuum S.P.vacuum)
    atTop _
  simp only [radiation_sum]
  exact hz

theorem admissible (h : S.Admissible) : (experiment S).Admissible where
  error k := h.error (k / 2)
  accuracy := by
    have ht : Tendsto (fun k : ℕ => k / 2) atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      filter_upwards [eventually_ge_atTop (2*k)] with n hn using (by omega)
    exact h.accuracy.comp ht
  duration := h.duration
  dense := dense h
  pairs k := by
    obtain ⟨v,w,hv,hw,ho,he⟩ := h.pairs (k / 2)
    refine ⟨trial v k hv.symm,trial w k hw.symm,rfl,rfl,inner_put _ _ _ |>.trans ho,?_⟩
    exact (input_energy_put S.D.incoming S.c.hbar _ v.ψ (h.domain v)).trans
      (he.trans (input_energy_put S.D.incoming S.c.hbar _ w.ψ (h.domain w)).symm)
  positive v := (mass h v).symm ▸ h.positive (original v)
  large v := by
    rw [mass h v]
    have hl := h.large (original v)
    rw [original_k v] at hl
    exact hl
  domain v := by
    rw [original_ψ v]
    apply (input_domain S.D.incoming _).mpr
    intro i
    by_cases hi : i = setting v.k
    · rw [hi,put_eq]
      exact h.domain _
    · rw [put_ne hi]
      exact S.D.incoming.frequency.domain.zero_mem
  prepare := prepare h
  balance := balance h
  past := incoming h.past
  neutral := neutral h.neutral
  records := calibrated h.records
  empty := empty h
  radiation := h.radiation
  covariance := covariant h.covariance

end
end Theory.EvaporationTag

/-!
## Correspondence is preserved, including amplitude tests

The extra label is constant. Every measured geometry, field moment,
and spectrum on a trial is the same as in the original theory. This
applies to tests of vectors before taking their norms as well.
-/

namespace Theory.EvaporationTag
open Filter EvaporationCopies EvaporationOperators EvaporationDynamics EvaporationReadout
open EvaporationCollapse EvaporationRadiation EvaporationField EvaporationMatching
open EvaporationGeometry EvaporationOrder EvaporationRecords EvaporationSpectrum
open EvaporationBands EvaporationPower EvaporationPackets
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]
    (D : Theory H K J) (b : Bool) (ψ : H)

section Fields

variable (O : Probes K J)

theorem word (n : ℕ) (l : List Field) (x : Total K (J n)) :
    (probes O).word n l (includeIn K (J n) b x) =
      includeIn K (J n) b (O.word n l x) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    change action (view K (J n)) (O.weyl n f)
      ((probes O).word n l (includeIn K (J n) b x)) = includeIn K (J n) b (O.weyl n f (O.word n l x))
    rw [ih,includeIn,action_select]

theorem state (l : List Field) (n : ℕ) :
    (probes O).state (theory D) (put b ψ) l n =
      includeIn K (J n) b (O.state D ψ l n) := by
  change (probes O).word n l (copyMap (D.prepare n) (put b ψ)) = _
  rw [copyMap_put, word]
  rfl

theorem moment (l : List Field) :
    (probes O).characteristic (theory D) (put b ψ) l = O.characteristic D ψ l := by
  funext n
  change ⟪copyMap (D.prepare n) (put b ψ), (probes O).state (theory D) (put b ψ) l n⟫_ℂ = _
  rw [copyMap_put,state,LinearIsometry.inner_map_map]
  rfl

theorem stress (l : List Field) (p : Event) (i j : Axis) :
    (probes O).stressAt (theory D) (put b ψ) l p i j = O.stressAt D ψ l p i j := by
  funext n
  let Q := view K (J n)
  let y := (twice Q (D.total n)).flow.U (p 0) ((probes O).state (theory D) (put b ψ) l n)
  change ⟪y,duplicate Q (O.stress n (space p) i j) y⟫_ℂ = _
  unfold y Q
  rw [state,includeIn,evolve_select,duplicate_select,LinearIsometry.inner_map_map]
  rfl

variable {D ψ O} {ℏ L ε r : ℝ} {X : Chart} {G : Propagator X} {φ : Field} {T : Tensor}

theorem reads (h : O.Reads D X ψ T) : (probes O).Reads (theory D) X (put b ψ) T := by
  intro p hp i j
  rw [stress]
  refine ⟨?_,(h p hp i j).2⟩
  refine (h p hp i j).1.congr' (.of_forall fun n => ?_)
  let x := (theory D).history n (p 0) (put b ψ)
  change _ = ⟪x,duplicate (view K (J n)) (O.metric n (space p) i j) x⟫_ℂ
  unfold x
  rw [history_put,includeIn,duplicate_select,LinearIsometry.inner_map_map]
  rfl

theorem coupled (h : O.Coupled D ℏ L ε r X G ψ φ T) :
    (probes O).Coupled (theory D) ℏ L ε r X G (put b ψ) φ T := by
  intro f hf p hp i j
  simp only [stress]
  exact h f hf p hp i j

theorem scalar (h : O.Scalar D ℏ L ε r X G ψ φ) :
    (probes O).Scalar (theory D) ℏ L ε r X G (put b ψ) φ where
  noncommuting := h.noncommuting
  antisymmetric := h.antisymmetric
  moments l hl := by rw [moment]; exact h.moments l hl
  zero l hl := by
    simp only [state, ← map_sub, LinearIsometry.norm_map]
    exact h.zero l hl
  product f g l hl := by
    simp only [state, ← map_smul, ← map_sub, LinearIsometry.norm_map]
    exact h.product f g l hl
  shell f l hf hl := by
    simp only [state, ← map_sub, LinearIsometry.norm_map]
    exact h.shell f l hf hl
  regular f l hl := by
    simp only [moment]
    exact h.regular f l hl
  mean f hf := by
    simp only [moment]
    exact h.mean f hf
  equation := h.equation

end Fields

section Counters

variable (O : Counters K J)

omit [CompleteSpace K] in
private theorem acts_on_block {I : Type} [Fintype I] (A : K →L[ℂ] K) (x : Total K I) :
    amplify (Option (Label I)) A (includeIn K I b x) =
      includeIn K I b (amplify (Option I) A x) := by
  apply (view K I).injective
  apply PiLp.ext
  intro c
  have he (v : Total K (Label I)) : view K I (amplify (Option (Label I)) A v) c =
      amplify (Option I) A (view K I v c) := rfl
  rw [he, includeIn, select_apply, select_apply]
  by_cases hc : c = b <;> simp [hc,put_eq,put_ne]

theorem response (q : Mode) (u ω : ℝ) (n : ℕ) :
    (counters O).response (theory D) (put b ψ) q u ω n =
      includeIn K (J n) b (O.response D ψ q u ω n) := by
  change (twice (view K (J n)) (D.total n)).flow.U (-u)
    (amplify (Option (Label (J n))) (O.outgoing n q u ω)
      ((theory D).history n u (put b ψ))) = _
  rw [history_put, acts_on_block, includeIn, evolve_select]
  rfl

variable {D ψ O} {u r ω ε κ : ℝ} {q : Mode} {B : Bath} {error size N : Spectrum}

theorem vacuum {p : ∀ n, Total K (J n)}
    {A : ∀ n, Bool → Total K (J n) →L[ℂ] Total K (J n)}
    (h : Vacuum p A) : Vacuum (fun n => includeIn K (J n) b (p n))
      (fun n i => duplicate (view K (J n)) (A n i)) where
  empty i := by
    simp only [includeIn,duplicate_select,LinearIsometry.norm_map]
    exact h.empty i
  commutator i j := by
    simp only [includeIn,duplicate_adjoint,duplicate_select,← map_sub,LinearIsometry.inner_map_map]
    exact h.commutator i j

theorem pulled_eq {s : Species} {l : ℕ} {x : ℝ} (w : Wave s l x)
    (p : ∀ n, Total K (J n)) (A : ∀ n, Bool → Total K (J n) →L[ℂ] Total K (J n))
    (τ : ℕ → ℝ) (n : ℕ) :
    pulled (fun m => includeIn K (J m) b (p m))
      (fun m i => duplicate (view K (J m)) (A m i)) w τ n =
      includeIn K (J n) b (pulled p A w τ n) := by
  simp only [pulled,excitation,includeIn,duplicate_adjoint,duplicate_select,map_add,map_smul]

theorem scattering (h : O.Scattering D ψ u r ε B error size N) :
    (counters O).Scattering (theory D) (put b ψ) u r ε B error size N := by
  intro q ω hw hx
  obtain ⟨hv,ht,hc⟩ := h q ω hw hx
  let w := B.wave q.field q.degree (r * ω) ⟨q.allowed,hx⟩
  let p := fun n => D.prepare n ψ
  let A := fun n => O.incoming n q u r ω
  let v := fun n => includeIn K (J n) b (p n)
  let W := fun n i => duplicate (view K (J n)) (A n i)
  have he : (fun n => (theory D).prepare n (put b ψ)) = v :=
    funext fun n => copyMap_put (D.prepare n) ψ b
  dsimp only
  rw [he]
  refine ⟨vacuum b hv,?_,?_⟩
  · simp only [response, LinearIsometry.norm_map]
    exact ht
  · change Close ((counters O).response (theory D) (put b ψ) q u ω)
      (pulled v W w O.resolving) _ _ _
    constructor
    · simp only [response, v, W, pulled_eq, ← map_sub, LinearIsometry.norm_map]
      exact hc.small
    · simp only [response, v, W, pulled_eq, LinearIsometry.norm_map]
      exact hc.bounded

end Counters

section Spectra

variable {D ψ} {P : Port K} {ℏ t : ℝ} {N : Spectrum}

theorem observed (h : ObservedAt D P ℏ ψ t) :
    ObservedAt (theory D) P ℏ (put b ψ) t :=
  ⟨measurable_put _ b h.1, fun s l a c ha hc => measurable_put _ b (h.2 s l a c ha hc)⟩

theorem resolved (h : ResolvedFlux D P ℏ ψ t N) :
    ResolvedFlux (theory D) P ℏ (put b ψ) t N where
  excluded := h.excluded
  regular := h.regular
  positive := h.positive
  finite := h.finite
  density s l a c ha hc := by
    rw [emitted_put]
    exact h.density s l a c ha hc
  total := by rw [emitted_put]; exact h.total
  no_escape := by
    simp only [partialPower,emitted_put]
    exact h.no_escape

theorem spectrum (S : Setup H K J) (ψ : H) :
    (experiment S).spectrum (put b ψ) = S.spectrum ψ := by
  change occupation (theory S.D) S.P S.c.hbar (put b ψ) = _
  unfold Setup.spectrum occupation
  simp only [emitted_put]

end Spectra

variable {S : Setup H K J} {C : Comparison S}

def comparison (C : Comparison S) : Comparison (experiment S) where
  bath := C.bath
  κ := C.κ
  error := C.error
  size := C.size
  scene v := C.scene (original v)

theorem tolerance (v : Trial (experiment S).F) :
    (experiment S).F.tolerance v.k = S.F.tolerance (original v).k := by
  rw [original_k v]
  rfl

theorem energy_eq (v : Trial (experiment S).F) :
    (experiment S).energy v.ψ = S.energy (original v).ψ := by
  rw [original_ψ v]
  exact emitted_put S.D S.D.outgoing _ _ _

theorem spectrum_eq (v : Trial (experiment S).F) :
    (experiment S).spectrum v.ψ = S.spectrum (original v).ψ := by
  rw [original_ψ v]
  exact spectrum _ S _

theorem location (h : C.Physical) (v : Trial (experiment S).F) :
    (comparison C).Location v := by
  unfold Comparison.Location
  rw [mass h.setup v,tolerance]
  exact h.collapse (original v)

theorem correspondence (h : C.Physical) (v : Trial (experiment S).F) :
    (comparison C).Correspondence v := by
  obtain ⟨hr,hs,hc,he⟩ := h.fields (original v)
  unfold Comparison.Correspondence
  rw [mass h.setup v,tolerance,original_ψ v]
  exact ⟨reads _ hr,scalar _ hs,coupled _ hc,he⟩

theorem accounting (h : C.Physical) (v : Trial (experiment S).F) :
    (comparison C).Accounting v := by
  unfold Comparison.Accounting
  rw [energy_eq v,mass h.setup v,original_ψ v]
  obtain ⟨hi,ht⟩ := h.ledger (original v)
  exact ⟨hi,fun u hu => ⟨observed _ (ht u hu).1,(ht u hu).2⟩⟩

theorem radiates (h : C.Physical) (v : Trial (experiment S).F) :
    (comparison C).Radiates v := by
  unfold Comparison.Radiates
  rw [mass h.setup v,tolerance,energy_eq v,spectrum_eq v,original_ψ v]
  obtain ⟨ha,hb,hd,hc,hl,hf⟩ := h.slow (original v)
  refine ⟨ha,hb,hd,hc,hl,?_⟩
  intro u hu
  obtain ⟨hr,hs,hg⟩ := hf u hu
  exact ⟨resolved _ hr,scattering _ hs,hg⟩

/-- No change to the macroscopic error parameters, the comparison
geometry of a trial or the reference scattering family is needed. -/
theorem physical (h : C.Physical) : (comparison C).Physical :=
  ⟨admissible h.setup,h.greybody,h.integrable_error,location h,correspondence h,
   accounting h,radiates h⟩

end
end Theory.EvaporationTag

/-!
## A limitation of the stated physical tests

Given any qualifying model, adjoining a perfectly isolated two-state
degree of freedom gives a qualifying model with a fixed obstruction.
The extra degree is allowed among the inaccessible records. This is a
test of the logical scope of the assumptions. Existence of a qualifying
theory and the fate of information in a particular microscopic theory
are separate problems.
-/

namespace Theory.EvaporationTag
open Filter EvaporationCopies EvaporationDynamics EvaporationReadout EvaporationRecords
open EvaporationOrder EvaporationTests EvaporationVerdict EvaporationProblem EvaporationCollapse
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι : Type} (B : HilbertBasis ι ℂ K)

private theorem diagonal_bound {I : Type} [Fintype I] (T : Emission H K I)
    {ψ : H} (hψ : ‖ψ‖ = 1) (s : Finset ι) : blockSquare B T.radiation ψ ψ s ≤ 1 := by
  have ht := EvaporationDeficit.controls B T ψ 0 ∅ s
  have h₁ : blockSquare B T.radiation ψ 0 s = 0 := by
    simp [blockSquare,Emission.radiation,Emission.clean]
  have h₂ : blockSquare B T.radiation 0 ψ s = 0 := by
    simp [blockSquare,Emission.radiation,Emission.clean]
  have h₃ : blockSquare B T.radiation 0 0 s = 0 := by
    simp [blockSquare,Emission.radiation,Emission.clean]
  have hz : EvaporationDeficit.deficit B T.radiation ψ 0 ∅ = 0 := by
    simp [EvaporationDeficit.deficit,Purity.weight,qubitPurity,blockSquare]
  rw [hz,qubitPurity,h₁,h₂,h₃,hψ,norm_zero] at ht
  linarith

variable [CompleteSpace H] [CompleteSpace K] {J : ℕ → Type} [∀ n, Fintype (J n)]
    (D : Theory H K J)

/-- Two orthogonal inputs with identical radiation and no interference
in the available output. Both have the same input energy. -/
theorem indistinguishable (ℏ : ℝ) {ψ : H} (hd : ψ ∈ D.incoming.frequency.domain)
    (hu : ‖ψ‖ = 1) :
    ‖put false ψ‖ = 1 ∧ ‖put true ψ‖ = 1 ∧ ⟪put false ψ,put true ψ⟫_ℂ = 0 ∧
    (theory D).incoming.energy ℏ (put false ψ) = (theory D).incoming.energy ℏ (put true ψ) ∧
    ∀ z x y, ((theory D).emission z).radiation (put false ψ) (put false ψ) x y =
      ((theory D).emission z).radiation (put true ψ) (put true ψ) x y ∧
      ((theory D).emission z).radiation (put false ψ) (put true ψ) x y = 0 :=
  ⟨((put false).norm_map _).trans hu, ((put true).norm_map _).trans hu, orthogonal ψ ψ,
   (input_energy_put D.incoming ℏ false ψ hd).trans (input_energy_put D.incoming ℏ true ψ hd).symm,
   fun z x y => ⟨(diagonal D z false ψ ψ x y).trans (diagonal D z true ψ ψ x y).symm,
     off_diagonal D z ψ ψ x y⟩⟩

/-- In units with squared input weight four, the purity never exceeds
two. This bound already holds at every regulated sample and for every
finite detector window. -/
theorem bell_bound (z : Sample) {ψ : H} (hψ : ‖ψ‖ = 1) (s : Finset ι) :
    qubitPurity B ((theory D).emission z).radiation (put false ψ) (put true ψ) s ≤ 2 := by
  have hz (x y : K) : ((theory D).emission z).radiation (put true ψ) (put false ψ) x y = 0 := by
    rw [radiation_sum,Fintype.sum_bool,put_ne (by decide : false ≠ true),
      put_ne (by decide : true ≠ false)]
    simp [Emission.radiation,Emission.clean]
  have he : qubitPurity B ((theory D).emission z).radiation (put false ψ) (put true ψ) s =
      blockSquare B (D.emission z).radiation ψ ψ s + blockSquare B (D.emission z).radiation ψ ψ s := by
    simp [qubitPurity, blockSquare, diagonal, off_diagonal, hz]
  rw [he]
  linarith [diagonal_bound B (D.emission z) hψ s]

theorem bell_gap (p : Procedure) {ψ : H} (hψ : ‖ψ‖ = 1) :
    EvaporationDeficit.Shortfall B p.tail (theory D).emission (put true ψ) := by
  refine ⟨put false ψ,2,by norm_num,.of_forall fun z s => ?_⟩
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map,hψ]
  linarith [bell_bound B D z hψ s]

variable {D B} {S : Setup H K J}

theorem qualified (h : Qualified S) : Qualified (experiment S) := by
  obtain ⟨⟨C,hc⟩,ι,b,hi,ht⟩ := qualified_iff.mp h
  refine qualified_iff.mpr ⟨⟨comparison C,physical hc⟩,ι,b,?_,?_⟩
  · intro t hu
    exact tracked (D := S.D) (fun n => (n,t)) (hi t hu)
  · exact tracked (D := S.D) id ht

/-- The failure is witnessed by a fixed nonzero minor on the physical
tail. Neither a nonzero remnant nor an energy offset is used. -/
theorem failure (h : Qualified S) : Failure (experiment S) := by
  obtain ⟨⟨C,hc⟩,ι,b,hi,ht⟩ := qualified_iff.mp h
  obtain ⟨v,_⟩ := hc.setup.pairs 0
  have hv : v.ψ ≠ 0 := by intro hz; simpa [hz] using v.unit
  obtain ⟨i,hm⟩ := witness (D := S.D) id ht v.ψ hv
  exact negative_tests.mpr ⟨⟨comparison C,physical hc⟩,
    ⟨ι,b,fun t hu => tracked (D := S.D) (fun n => (n,t)) (hi t hu),tracked (D := S.D) id ht⟩,
    .inr (.inl ⟨put false v.ψ,put false v.ψ,b i,b i,put true v.ψ,b i,hm⟩)⟩

private theorem remnant_all {p : Procedure} (h : NoRemnant p.tail D.emission) (ψ : H) :
    Tendsto (fun z => (D.emission z).remnant ψ) p.tail (𝓝 0) := by
  by_cases hz : ψ = 0
  · simp [hz,Emission.remnant]
  let v := (‖ψ‖ : ℂ)⁻¹ • ψ
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,hz]
  have he : (‖ψ‖ : ℂ) • v = ψ := smul_inv_smul₀ (by simp [hz]) _
  have ht := (h v hv).const_mul (‖ψ‖ ^ 2)
  rw [mul_zero] at ht
  refine ht.congr' (.of_forall fun z => ?_)
  conv_rhs => rw [← he]
  simp [Emission.remnant,Finset.mul_sum,norm_smul,mul_pow]

theorem no_remnant {p : Procedure} (h : NoRemnant p.tail D.emission) :
    NoRemnant p.tail (theory D).emission := by
  intro ψ _
  have ht := (remnant_all h (ψ true)).add (remnant_all h (ψ false))
  rw [add_zero] at ht
  refine ht.congr' (.of_forall fun z => ?_)
  simpa only [Fintype.sum_bool] using (remnant_sum D z.1 z.2 ψ).symm

theorem clock {p : Procedure}
    (h : PhaseTest p.tail D.emission D.incoming.flow.U D.outgoing.flow.U) :
    PhaseTest p.tail (theory D).emission (theory D).incoming.flow.U (theory D).outgoing.flow.U := by
  intro t ψ χ x y
  have ht := (h t (ψ true) (χ true) x y).add (h t (ψ false) (χ false) x y)
  rw [add_zero] at ht
  refine ht.congr' (.of_forall fun z => ?_)
  change _ = ((theory D).emission z).radiation ((input D.incoming).flow.U t ψ) χ
    (D.outgoing.flow.U t x) y - ((theory D).emission z).radiation ψ χ x y
  simp only [radiation_sum,input_flow,Fintype.sum_bool]
  abel

/-- Starting from a recovery model gives an even sharper separation.
Both the flag and the clock still pass, and the Bondi mass of every
trial still tends to zero. -/
theorem separation (h : Recovery S) :
    Failure (experiment S) ∧
    NoRemnant Procedure.cutoffFirst.tail (experiment S).D.emission ∧
    PhaseTest Procedure.cutoffFirst.tail (experiment S).D.emission
      (experiment S).D.incoming.flow.U (experiment S).D.outgoing.flow.U ∧
    ∃ C : Comparison (experiment S), C.Physical ∧
      ∀ v, Tendsto (C.scene v).mass atTop (𝓝 0) := by
  obtain ⟨e,he,hu⟩ := h
  let _ := he.physical.setup.nontrivial
  obtain ⟨a,ha⟩ := exists_ne (0 : H)
  obtain ⟨hr,_,ht⟩ := (tests _ _ he.limits.tracked_first a ha).mp (he.order.mp hu)
  exact ⟨failure ⟨e,he⟩,no_remnant hr,clock ht,comparison e.calibration,physical he.physical,
    fun v => EvaporationMass.mass_zero he hu (original v)⟩

/-- No endpoint information is used to define this new experiment. -/
def extend (E : Experiment) : Experiment where
  input := Both E.input
  output := E.output
  labels := Labels E.labels
  setup := experiment E.setup

theorem countermodel_iff : Countermodel ↔ Realizable := by
  constructor
  · rintro ⟨E,h⟩
    exact ⟨E, verdict.mpr (.inr h)⟩
  · rintro ⟨E,h⟩
    exact ⟨extend E,failure h⟩

/-- The nonvacuous universal claim about this class of tests is false.
This statement does not assert the existence of a single physical model. -/
theorem not_forced : ¬ Forced := by
  intro h
  exact (forced_iff.mp h).2 (countermodel_iff.mpr h.1)

end
end Theory.EvaporationTag

/-! ## The two-copy construction also preserves energy tracking -/

namespace Theory.EvaporationTag
open Filter EvaporationDynamics EvaporationCopies EvaporationReadout EvaporationOrder
open EvaporationAccounting EvaporationRadiation EvaporationProblem EvaporationCollapse
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

theorem cap_sum (D : Theory H K J) (z : Sample) (ψ : Both H) {R : ℝ} (hR : 0 ≤ R) :
    cap ((theory D).emission z) ψ R = ∑ b, cap (D.emission z) (ψ b) R := by
  obtain ⟨n,t⟩ := z
  simp only [cap,Theory.emission,EvaporationReadout.read,EvaporationReadout.component_apply,
    LinearIsometryEquiv.norm_map,Fintype.sum_bool]
  change (∑ i, min ((detector (D.detector n)).cost i) R *
    ‖(theory D).history n t ψ (some i)‖ ^ 2) = _
  rw [Fintype.sum_sum_type,Fintype.sum_option,add_comm]
  change min 0 R * _ + _ + _ = _
  rw [min_eq_left hR,zero_mul,zero_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => congrArg (fun x => min ((D.detector n).cost i) R * ‖x‖ ^ 2)
      (component D n t ψ true (some i)))
    (Finset.sum_congr rfl fun i _ => congrArg (fun x => min ((D.detector n).cost i) R * ‖x‖ ^ 2)
      (component D n t ψ false (some i)))

theorem measured_sum (S : Setup H K J) (z : Sample) (ψ : Both H) :
    (experiment S).measuredEnergy ψ z = ∑ b, S.measuredEnergy (ψ b) z := by
  obtain ⟨n,t⟩ := z
  change ((theory S.D).emission (n,t)).residual ψ +
    energyAt (theory S.D) S.D.outgoing S.c.hbar ψ t n = _
  rw [residual_sum,energyAt_sum,← Finset.sum_add_distrib]
  rfl

variable {S : Setup H K J} {α : Type} {L : Filter α} {z : α → Sample}

/-- Even control of the high-energy tails does not detect the
additional label. Apply the original test to both components of
every requested input, at half the error. -/
theorem controlled [L.NeBot] (h : Controlled S L z) : Controlled (experiment S) L z := by
  classical
  constructor
  · intro ψ hd R hR
    have hd' := (input_domain S.D.incoming ψ).mp hd
    have ht (b) := tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp
      (h.clips _ (hd' b) R hR))
    have he (a) := cap_sum S.D (z a) ψ hR
    change Cauchy (map (fun a => cap ((theory S.D).emission (z a)) ψ R) L)
    simp only [he,Fintype.sum_bool]
    exact ((ht true).add (ht false)).cauchy_map
  · intro U hd ε hε
    let W := U.image (fun ψ => ψ true) ∪ U.image (fun ψ => ψ false)
    have hw : ∀ x ∈ W, x ∈ S.D.incoming.frequency.domain := by
      intro x hx
      rcases Finset.mem_union.mp hx with ht | hf
      · obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp ht
        exact (input_domain S.D.incoming ψ).mp (hd ψ hψ) true
      · obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp hf
        exact (input_domain S.D.incoming ψ).mp (hd ψ hψ) false
    obtain ⟨R,m,hR,hm,ht⟩ := h.tight W hw (ε / 2) (half_pos hε)
    refine ⟨R,m,hR,hm,?_⟩
    filter_upwards [ht] with a ha ψ hψ
    have ht' := ha (ψ true) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hψ))
    have hf' := ha (ψ false) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ))
    have he := read_sum (f := fun b => (S.D.emission (z a)).radiation (ψ b) (ψ b)) m
      (radiation_sum S.D (z a) ψ ψ)
    change (experiment S).measuredEnergy ψ (z a) ≤ cap ((theory S.D).emission (z a)) ψ R +
      reading m (((theory S.D).emission (z a)).radiation ψ ψ) + ε
    rw [measured_sum,cap_sum _ _ _ hR,he]
    simp only [Fintype.sum_bool]
    linarith

theorem energy_tight (h : EnergyTight S) : EnergyTight (experiment S) :=
  ⟨controlled h.1, fun t ht => controlled (h.2 t ht)⟩

theorem loss_with_energy (h : Qualified S) (ht : EnergyTight S) :
    Failure (experiment S) ∧ EnergyTight (experiment S) :=
  ⟨failure h,energy_tight ht⟩

end
end Theory.EvaporationTag

/-!
## The incoming distinction detects the extra hidden system

The same visible instruments act on the two orthogonal copies. Every
polynomial in them has the same expectation on the two incident inputs.
Thus the construction proving non-entailment for the weaker class is
excluded by the incoming condition in the main problem. This closes the
input side only. Idle degrees of freedom can still join the radiation.
-/

namespace Theory.EvaporationTag
open EvaporationCopies EvaporationInput EvaporationCollapse EvaporationDynamics
open EvaporationReadout EvaporationField EvaporationOrder EvaporationQuestion
open scoped InnerProductSpace
noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

theorem polynomial (O : Probes K J) (n : ℕ) (a : Test) :
    a.operator (probes O) n = duplicate (view K (J n)) (a.operator O n) := by
  let Q := view K (J n)
  induction a with
  | identity =>
    apply ContinuousLinearMap.ext
    intro x
    apply Q.injective
    apply PiLp.ext
    intro b
    rw [Test.operator, Test.operator, duplicate_apply]
    rfl
  | weyl f =>
    apply ContinuousLinearMap.ext
    intro x
    apply Q.injective
    apply PiLp.ext
    intro b
    change Q (action Q (O.weyl n f) x) b = Q (duplicate Q _ x) b
    rw [action_apply,duplicate_apply]
    rfl
  | metric | stress => rfl
  | add a c ha hc =>
    rw [Test.operator, Test.operator,ha,hc]
    apply ContinuousLinearMap.ext
    intro x
    apply (view K (J n)).injective
    apply PiLp.ext
    intro b
    simp only [add_apply,map_add,PiLp.add_apply,duplicate_apply]
  | mul a c ha hc =>
    rw [Test.operator, Test.operator,ha,hc]
    apply ContinuousLinearMap.ext
    intro x
    apply (view K (J n)).injective
    apply PiLp.ext
    intro b
    simp only [ContinuousLinearMap.comp_apply,duplicate_apply]
  | scale c a ha =>
    rw [Test.operator, Test.operator,ha]
    apply ContinuousLinearMap.ext
    intro x
    apply (view K (J n)).injective
    apply PiLp.ext
    intro b
    simp only [smul_apply,map_smul,PiLp.smul_apply,duplicate_apply]
  | adjoint a ha => rw [Test.operator,Test.operator,ha,duplicate_adjoint]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Setup H K J}

theorem same_incident (S : Setup H K J) (b : Bool) (a : Test) (ψ : H) (z : Sample) :
    mean (experiment S).O (incident (experiment S)) a (put b ψ) z =
      mean S.O (incident S) a ψ z := by
  have he : incident (experiment S) z (put b ψ) = includeIn K (J z.1) b (incident S z ψ) := by
    change copyMap (S.injection z.1) ((input S.D.incoming).flow.U (-z.2) (put b ψ)) = _
    rw [input_put,copyMap_put]
    rfl
  unfold mean
  rw [he, show (experiment S).O = probes S.O from rfl,polynomial,includeIn,
    duplicate_select,LinearIsometry.inner_map_map]

/-- This failure is independent of the time, distance and norm
restrictions. The two copies give identical expectations even if all
these restrictions are removed. -/
theorem invisible (h : S.Admissible) : ¬ Visible (experiment S) := by
  obtain ⟨v,_⟩ := h.pairs 0
  have hne : ¬ ∃ c : ℂ, put true v.ψ = c • put false v.ψ := by
    rintro ⟨c,hc⟩
    have he := congrArg (fun x : Both H => x true) hc
    simp only [put_eq,PiLp.smul_apply,put_ne (by decide : true ≠ false),smul_zero] at he
    simpa [he] using v.unit
  intro hv
  obtain ⟨δ,hd,ht⟩ := hv (put false v.ψ) (put true v.ψ)
    (((put false).norm_map _).trans v.unit) (((put true).norm_map _).trans v.unit) hne
  obtain ⟨s,a,_,ha⟩ := ht.exists
  obtain ⟨n,_,hn⟩ := ha.exists
  rw [same_incident, same_incident, dist_self] at hn
  exact hd.not_ge hn

theorem excluded (h : EvaporationProblem.Qualified S) :
    EvaporationProblem.Failure (experiment S) ∧ ¬ Ready (experiment S) ∧
      ¬ Negative (experiment S) := by
  obtain ⟨e,hv⟩ := h
  have hn := invisible hv.physical.setup
  exact ⟨failure ⟨e,hv⟩,fun he => hn he.1,fun he => hn he.1⟩

end
end Theory.EvaporationTag
