import FromAxioms.EvaporationProblem

/-!
# Energy in the limiting state

Probability convergence, even in trace norm, permits a vanishing
probability at diverging energy to carry a finite energy. Test bounded
lower estimates on the visible state and capped costs on the labels.
For each finite set of inputs they must jointly capture the detector
sum up to any prescribed tolerance. The two energy limits and the
balance in the limiting states are conclusions of this test.
-/

namespace FromAxioms.EvaporationAccounting
open Filter EvaporationCollapse EvaporationDynamics EvaporationOrder EvaporationTests
open EvaporationProblem EvaporationRadiation EvaporationRecords
open scoped Topology InnerProductSpace
noncomputable section

section Limits
variable {α I J : Type} {L : Filter α}

/-- Lower readings that exhaust a quantity eventually, with the reading
fixed before varying the sample, determine its limit. -/
theorem exhaust {f : I → α → ℝ} {u : I → ℝ} {p : α → ℝ}
    (hf : ∀ i, Tendsto (f i) L (𝓝 (u i))) (hl : ∀ i, f i ≤ᶠ[L] p)
    (hb : BddAbove (Set.range u))
    (ht : ∀ ε > 0, ∃ i, ∀ᶠ a in L, p a ≤ f i a + ε) :
    IsLUB (Set.range u) (sSup (Set.range u)) ∧
      Tendsto p L (𝓝 (sSup (Set.range u))) := by
  obtain ⟨i₀,_⟩ := ht 1 one_pos
  have hn : (Set.range u).Nonempty := ⟨_,i₀,rfl⟩
  refine ⟨isLUB_csSup hn hb, tendsto_order.2 ⟨?_,?_⟩⟩
  · intro b h
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup hn h
    filter_upwards [(hf i).eventually (lt_mem_nhds hi),hl i] with a ha hb'
    exact lt_of_lt_of_le ha hb'
  · intro b h
    let ε := (b - sSup (Set.range u)) / 2
    obtain ⟨i,hi⟩ := ht ε (half_pos (sub_pos.mpr h))
    have he : u i < b - ε := by
      have h' := le_csSup hb (Set.mem_range_self i)
      dsimp [ε]
      linarith
    filter_upwards [hi,(hf i).eventually (gt_mem_nhds he)] with a ha hb'
    exact lt_of_le_of_lt ha (lt_sub_iff_add_lt.mp hb')

/-- Total conservation and joint approximation imply separate limits.
Only the sum is assumed to converge. -/
theorem split_limit [L.NeBot] {f : I → α → ℝ} {g : J → α → ℝ} {u : I → ℝ} {v : J → ℝ}
    {p q : α → ℝ} {m : ℝ}
    (hf : ∀ i, Tendsto (f i) L (𝓝 (u i))) (hg : ∀ j, Tendsto (g j) L (𝓝 (v j)))
    (hp : ∀ i, f i ≤ᶠ[L] p) (hq : ∀ j, g j ≤ᶠ[L] q)
    (hm : Tendsto (fun a => p a + q a) L (𝓝 m))
    (ht : ∀ ε > 0, ∃ i j, ∀ᶠ a in L, p a + q a ≤ f i a + g j a + ε) :
    IsLUB (Set.range u) (sSup (Set.range u)) ∧ IsLUB (Set.range v) (sSup (Set.range v)) ∧
    Tendsto p L (𝓝 (sSup (Set.range u))) ∧ Tendsto q L (𝓝 (sSup (Set.range v))) ∧
    sSup (Set.range u) + sSup (Set.range v) = m := by
  obtain ⟨i₀,j₀,_⟩ := ht 1 one_pos
  have h (i j) : u i + v j ≤ m := by
    refine le_of_tendsto_of_tendsto ((hf i).add (hg j)) hm ?_
    filter_upwards [hp i,hq j] with a ha hb using add_le_add ha hb
  have hu : BddAbove (Set.range u) := by
    refine ⟨m - v j₀,?_⟩
    rintro _ ⟨i,rfl⟩
    exact le_sub_iff_add_le.mpr (h i j₀)
  have hv : BddAbove (Set.range v) := by
    refine ⟨m - u i₀,?_⟩
    rintro _ ⟨j,rfl⟩
    exact le_sub_iff_add_le'.mpr (h i₀ j)
  have ht₁ : ∀ ε > 0, ∃ i, ∀ᶠ a in L, p a ≤ f i a + ε := by
    intro ε hε
    obtain ⟨i,j,hij⟩ := ht ε hε
    refine ⟨i,?_⟩
    filter_upwards [hij,hq j] with a ha hb
    linarith
  have ht₂ : ∀ ε > 0, ∃ j, ∀ᶠ a in L, q a ≤ g j a + ε := by
    intro ε hε
    obtain ⟨i,j,hij⟩ := ht ε hε
    refine ⟨j,?_⟩
    filter_upwards [hij,hp i] with a ha hb
    linarith
  obtain ⟨hu',hp'⟩ := exhaust hf hp hu ht₁
  obtain ⟨hv',hq'⟩ := exhaust hg hq hv ht₂
  exact ⟨hu',hv',hp',hq',tendsto_nhds_unique (hp'.add hq') hm⟩

end Limits

/-! ## Fixed lower estimates and bounded label costs -/

variable {K : Type}

/-- A bounded test of a state by finitely many matrix elements.
The sign of an individual coefficient is unrestricted. -/
abbrev Meter (K : Type) := List (ℝ × K × K)

def reading (m : Meter K) (F : K → K → ℂ) : ℝ :=
  (m.map fun z => z.1 * (F z.2.1 z.2.2).re).sum

theorem read_limit {α : Type} {L : Filter α} {F : α → K → K → ℂ} {f : K → K → ℂ}
    (m : Meter K) (h : ∀ x y, Tendsto (fun i => F i x y) L (𝓝 (f x y))) :
    Tendsto (fun i => reading m (F i)) L (𝓝 (reading m f)) := by
  induction m with
  | nil => exact tendsto_const_nhds
  | cons z _ ih =>
    simp only [reading,List.map_cons,List.sum_cons] at ih ⊢
    exact ((Complex.continuous_re.tendsto _ |>.comp (h z.2.1 z.2.2)).const_mul z.1).add ih

theorem read_sum {ι : Type} [Fintype ι] {F : K → K → ℂ} {f : ι → K → K → ℂ}
    (m : Meter K) (h : ∀ x y, F x y = ∑ i, f i x y) :
    reading m F = ∑ i, reading m (f i) := by
  induction m with
  | nil => simp [reading]
  | cons z _ ih =>
    simp only [reading,List.map_cons,List.sum_cons] at ih ⊢
    rw [h,Complex.re_sum,Finset.mul_sum,Finset.sum_add_distrib,ih]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

def pure (x : K) (y z : K) := ⟪y,x⟫_ℂ * ⟪x,z⟫_ℂ

/-- Check the bound only on the generator domain. We do not require
a bounded Hamiltonian or a discrete spectrum. -/
def Below (A : Hamiltonian K) (ℏ : ℝ) (m : Meter K) : Prop :=
  ∀ x u, A.Acts x u → reading m (pure x) ≤ A.energy ℏ x

def estimates (A : Hamiltonian K) (ℏ : ℝ) (F : K → K → ℂ) : Set ℝ :=
  Set.range fun m : {m // Below A ℏ m} => reading m.val F

theorem zero_below (A : Hamiltonian K) {ℏ : ℝ} (hℏ : 0 ≤ ℏ) : Below A ℏ [] :=
  fun _ _ hx => A.nonneg _ hℏ hx

/-- A finite lower reading that is exact on the ray x. -/
def projection (ℏ : ℝ) (x u : K) : Meter K :=
  [(ℏ * 2,u,x),(-(ℏ * (⟪x,u⟫_ℂ).re),x,x)]

omit [CompleteSpace K] in
theorem projection_eq (ℏ : ℝ) (x u : K) (F : K → K → ℂ) :
    reading (projection ℏ x u) F = EvaporationMass.lower ℏ x u F := by
  simp only [projection,reading,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    EvaporationMass.lower]
  ring

theorem projection_below (A : Hamiltonian K) {ℏ : ℝ} (hℏ : 0 ≤ ℏ) {x u : K}
    (h : A.Acts x u) : Below A ℏ (projection ℏ x u) := by
  intro y v g
  rw [projection_eq]
  have hp := A.nonneg ℏ hℏ (EvaporationMass.subtract A h g ⟪x,y⟫_ℂ)
  rw [EvaporationMass.projection A ℏ h g] at hp
  exact sub_nonneg.mp hp

/-- The bounded definition recovers the original energy on unit
vectors in the generator domain, including degenerate eigenstates. -/
theorem pure_energy (A : Hamiltonian K) {ℏ : ℝ} (hℏ : 0 ≤ ℏ) {x u : K}
    (h : A.Acts x u) (hx : ‖x‖ = 1) :
    IsGreatest (estimates A ℏ (pure x)) (A.energy ℏ x) := by
  constructor
  · refine ⟨⟨projection ℏ x u,projection_below A hℏ h⟩,?_⟩
    change reading (projection ℏ x u) _ = _
    rw [projection_eq,EvaporationMass.saturated ℏ x u hx (f := pure x) (fun _ _ => rfl),A.energy_eq ℏ h]
  · rintro _ ⟨m,rfl⟩
    exact m.property x u h

theorem read_le (D : Theory H K J) (ℏ : ℝ) {m : Meter K} (hm : Below D.outgoing ℏ m)
    (ψ : H) (z : Sample)
    (hd : ∀ i, D.history z.1 z.2 ψ i ∈ D.outgoing.frequency.domain) :
    reading m ((D.emission z).radiation ψ ψ) ≤ energyAt D D.outgoing ℏ ψ z.2 z.1 := by
  let T := D.emission z
  have hr (a b : K) : T.radiation ψ ψ a b = ∑ i, pure (T.op i ψ) a b := by
    rw [← T.gram]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Emission.slice_apply, inner_conj_symm,pure]
  rw [read_sum (f := fun i => pure (T.op i ψ)) m hr]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : T.op i ψ = D.outgoing.flow.U (-z.2) (D.history z.1 z.2 ψ i) :=
    EvaporationReadout.op _ _ _ _ _
  have ht := Hamiltonian.translate D.outgoing (x := D.history z.1 z.2 ψ i)
    (u := D.outgoing.frequency ⟨_, hd i⟩) ⟨hd i,rfl⟩ (-z.2)
  rw [he]
  exact (hm _ _ ht).trans_eq (Hamiltonian.invariant _ _ _ (hd i))

section Costs
variable {I : Type} [Fintype I] (T : Emission H K I) (ψ : H) (R : ℝ)

def cap := ∑ j, min (T.cost j) R * ‖T.branch j ψ‖ ^ 2

omit [CompleteSpace H] [CompleteSpace K] in
theorem cap_bounds (hR : 0 ≤ R) :
    0 ≤ cap T ψ R ∧ cap T ψ R ≤ R * ‖ψ‖ ^ 2 ∧ cap T ψ R ≤ T.residual ψ := by
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (le_min (T.nonneg j) hR) (sq_nonneg _),?_,?_⟩
  · rw [← T.balance ψ,mul_add,Finset.mul_sum]
    refine le_add_of_nonneg_of_le (mul_nonneg hR (sq_nonneg _)) (Finset.sum_le_sum ?_)
    exact fun j _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  · exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)

end Costs

/-! ## A physical balance at each stage of the limit -/

variable {α : Type} {L : Filter α} {z : α → Sample} {S : Setup H K J}

/-- A regulator-independent lower estimate must suffice for any
finite menu of input vectors. Both arms must fit the *same* energy
budget, also on superpositions. The cap can depend on the menu and
the tolerance. It cannot diverge with the sample. -/
structure Controlled (S : Setup H K J) (L : Filter α) (z : α → Sample) : Prop where
  clips : ∀ ψ ∈ S.D.incoming.frequency.domain, ∀ R : ℝ, 0 ≤ R →
    Cauchy (map (fun a => cap (S.D.emission (z a)) ψ R) L)
  tight : ∀ U : Finset H, (∀ ψ ∈ U, ψ ∈ S.D.incoming.frequency.domain) →
    ∀ ε : ℝ, 0 < ε → ∃ (R : ℝ) (m : Meter K), 0 ≤ R ∧ Below S.D.outgoing S.c.hbar m ∧
      ∀ᶠ a in L, ∀ ψ ∈ U, S.measuredEnergy ψ (z a) ≤
        cap (S.D.emission (z a)) ψ R +
        reading m ((S.D.emission (z a)).radiation ψ ψ) + ε

/-- Test the continuum at every finite time as well as the physical
late-time limit. No output state or terminal mass is supplied. -/
def EnergyTight (S : Setup H K J) : Prop :=
  Controlled S Procedure.cutoffFirst.tail id ∧
  ∀ t : ℝ, 0 ≤ t → Controlled S atTop (fun n : ℕ => (n,t))

def clipped (S : Setup H K J) (L : Filter α) (z : α → Sample) (ψ : H) (R : {r : ℝ // 0 ≤ r}) :=
  L.limUnder (fun a => cap (S.D.emission (z a)) ψ R.val)

def hidden (S : Setup H K J) (L : Filter α) (z : α → Sample) (ψ : H) :=
  sSup (Set.range (clipped S L z ψ))

def visible (S : Setup H K J) (L : Filter α) (z : α → Sample) (ψ : H) :=
  sSup (estimates S.D.outgoing S.c.hbar (kernel L (fun a => S.D.emission (z a)) ψ ψ))

/-- Both real suprema exist and the actual unbounded readings converge
to them. Their sum is exactly the incident energy. -/
structure Ledger (S : Setup H K J) (L : Filter α) (z : α → Sample) (ψ : H) : Prop where
  hidden_lub : IsLUB (Set.range (clipped S L z ψ)) (hidden S L z ψ)
  visible_lub : IsLUB
    (estimates S.D.outgoing S.c.hbar (kernel L (fun a => S.D.emission (z a)) ψ ψ))
    (visible S L z ψ)
  hidden_limit : Tendsto (fun a => (S.D.emission (z a)).residual ψ) L (𝓝 (hidden S L z ψ))
  visible_limit : Tendsto
    (fun a => energyAt S.D S.D.outgoing S.c.hbar ψ (z a).2 (z a).1) L (𝓝 (visible S L z ψ))
  balance : hidden S L z ψ + visible S L z ψ = S.mass ψ

theorem Controlled.ledger [L.NeBot] (hc : Controlled S L z)
    (hk : KernelCauchy L (fun a => S.D.emission (z a))) {ψ : H}
    (hd : ψ ∈ S.D.incoming.frequency.domain)
    (ho : ∀ᶠ a in L, ∀ i, S.D.history (z a).1 (z a).2 ψ i ∈ S.D.outgoing.frequency.domain)
    (hm : Tendsto (fun a => S.measuredEnergy ψ (z a)) L (𝓝 (S.mass ψ))) :
    Ledger S L z ψ := by
  let f (R : {r : ℝ // 0 ≤ r}) (a : α) := cap (S.D.emission (z a)) ψ R.val
  let g (m : {m // Below S.D.outgoing S.c.hbar m}) (a : α) :=
    reading m.val ((S.D.emission (z a)).radiation ψ ψ)
  let k := kernel L (fun a => S.D.emission (z a)) ψ ψ
  let v (m : {m // Below S.D.outgoing S.c.hbar m}) := reading m.val k
  let p (a : α) := (S.D.emission (z a)).residual ψ
  let q (a : α) := energyAt S.D S.D.outgoing S.c.hbar ψ (z a).2 (z a).1
  have hf (R) : Tendsto (f R) L (𝓝 (clipped S L z ψ R)) :=
    tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (hc.clips ψ hd _ R.property))
  have hg (m) : Tendsto (g m) L (𝓝 (v m)) :=
    read_limit (F := fun a => (S.D.emission (z a)).radiation ψ ψ) m.val
      (matrix _ hk ψ ψ)
  have hp (R) : f R ≤ᶠ[L] p :=
    .of_forall fun a => (cap_bounds _ _ _ R.property).2.2
  have hq (m) : g m ≤ᶠ[L] q :=
    ho.mono fun a ha => read_le S.D _ m.property ψ (z a) ha
  have ht : ∀ ε > 0, ∃ R m, ∀ᶠ a in L, p a + q a ≤ f R a + g m a + ε := by
    intro ε hε
    obtain ⟨R,m,hR,hg',ha⟩ := hc.tight {ψ} (by simpa) ε hε
    exact ⟨⟨R,hR⟩,⟨m,hg'⟩,ha.mono fun a ha' => ha' ψ (Finset.mem_singleton_self _)⟩
  obtain ⟨hi,hj,hr,he,hb⟩ := split_limit hf hg hp hq hm ht
  exact ⟨hi,hj,hr,he,hb⟩

theorem EnergyTight.first (hc : EnergyTight S) {e : Evidence S} (h : Valid e) {ψ : H}
    (hd : ψ ∈ S.D.incoming.frequency.domain) {t : ℝ} (ht : 0 ≤ t) :
    Ledger S atTop (fun n : ℕ => (n,t)) ψ :=
  hc.2 t ht |>.ledger (h.limits.continuum t ht).matrix_cauchy hd
    (h.physical.setup.balance ψ hd t ht).1.1 (h.physical.setup.detectors hd ht)

theorem EnergyTight.final (hc : EnergyTight S) {e : Evidence S} (h : Valid e) {ψ : H}
    (hd : ψ ∈ S.D.incoming.frequency.domain) :
    Ledger S Procedure.cutoffFirst.tail id ψ :=
  hc.1.ledger h.limits.tracked_first.matrix_cauchy hd (h.first.accounted ψ hd).1.1
    (h.first.accounted ψ hd).1.2

open EvaporationChannel EvaporationDensity

variable [L.NeBot] {e : Evidence S} {ψ : H}

theorem Ledger.nonnegative (h : Ledger S L z ψ) :
    0 ≤ hidden S L z ψ ∧ 0 ≤ visible S L z ψ := by
  constructor
  · apply ge_of_tendsto h.hidden_limit
    exact .of_forall fun a => Finset.sum_nonneg fun i _ =>
      mul_nonneg ((S.D.emission (z a)).nonneg i) (sq_nonneg _)
  · exact h.visible_lub.1 ⟨⟨[],zero_below S.D.outgoing S.c.quantum.le⟩,rfl⟩

/-- The energy of the actual output density operator. The conclusion
does not require a pure output. -/
theorem Ledger.state (h : Ledger S L z ψ) {ι : Type} {b : HilbertBasis ι ℂ K}
    (ht : Tracked b L (fun a => S.D.emission (z a))) (hu : ‖ψ‖ = 1) :
    let σ := action ht ⟨InnerProductSpace.rankOne ℂ ψ ψ,matrix_unit ψ ψ⟩
    State σ ∧ IsLUB (estimates S.D.outgoing S.c.hbar (fun x y => ⟪x,σ y⟫_ℂ))
      (visible S L z ψ) := by
  refine ⟨action_state ht (pure_state ψ hu),?_⟩
  simp only [action_entry]
  exact h.visible_lub

omit [L.NeBot] in
theorem Ledger.pure_output (h : Ledger S L z ψ) {x u : K}
    (hx : S.D.outgoing.Acts x u) (hu : ‖x‖ = 1)
    (hf : ∀ y w, kernel L (fun a => S.D.emission (z a)) ψ ψ y w = ⟪y,x⟫_ℂ * ⟪x,w⟫_ℂ) :
    visible S L z ψ = S.D.outgoing.energy S.c.hbar x := by
  have he : kernel L (fun a => S.D.emission (z a)) ψ ψ = pure x :=
    funext fun y => funext (hf y)
  have hl := h.visible_lub
  rw [he] at hl
  exact hl.unique (pure_energy S.D.outgoing S.c.quantum.le hx hu).isLUB

theorem EnergyTight.at_time (hc : EnergyTight S) (h : Valid e)
    (v : Trial S.F) {t : ℝ} (ht : 0 ≤ t) :
    hidden S atTop (fun n => (n,t)) v.ψ = (e.calibration.scene v).mass t ∧
    visible S atTop (fun n => (n,t)) v.ψ = S.energy v.ψ t := by
  have hl := hc.first h (h.physical.setup.domain v) ht
  exact ⟨tendsto_nhds_unique hl.hidden_limit (h.physical.residual_limit v ht),
    tendsto_nhds_unique hl.visible_limit (read_energy S.D ((h.physical.ledger v).2 t ht).1.1)⟩

/-- Even in the information-loss case the two late limits exist.
The Bondi mass reads the energy still inaccessible at the endpoint. -/
theorem EnergyTight.bondi (hc : EnergyTight S) (h : Valid e) (v : Trial S.F) :
    Tendsto (e.calibration.scene v).mass atTop (𝓝 (hidden S Procedure.cutoffFirst.tail id v.ψ)) ∧
    Tendsto (S.energy v.ψ) atTop (𝓝 (visible S Procedure.cutoffFirst.tail id v.ψ)) := by
  have hl := hc.final h (h.physical.setup.domain v)
  constructor
  · exact (cutoff_then_time (f := fun z => (S.D.emission z).residual v.ψ)
      (fun _ ht => h.physical.residual_limit v ht)).mp hl.hidden_limit
  · exact (cutoff_then_time (f := fun z => energyAt S.D S.D.outgoing S.c.hbar v.ψ z.2 z.1)
      (g := S.energy v.ψ) (fun t ht => read_energy S.D ((h.physical.ledger v).2 t ht).1.1)).mp
      hl.visible_limit

theorem EnergyTight.bondi_zero (hc : EnergyTight S) (h : Valid e) (v : Trial S.F) :
    Tendsto (e.calibration.scene v).mass atTop (𝓝 0) ↔
    visible S Procedure.cutoffFirst.tail id v.ψ = S.mass v.ψ := by
  have ht := (hc.bondi h v).1
  have hb := (hc.final h (h.physical.setup.domain v)).balance
  constructor
  · intro h0
    rw [tendsto_nhds_unique ht h0,zero_add] at hb
    exact hb
  · intro he
    have hz : hidden S Procedure.cutoffFirst.tail id v.ψ = 0 := by linarith
    rwa [hz] at ht

end
end FromAxioms.EvaporationAccounting

/-! ## Exact energy at every cutoff can disappear in the limit -/

namespace FromAxioms.EvaporationAccounting.Rare
open Filter EvaporationRecords
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def chance (n : ℕ) := ((n : ℝ) + 1)⁻¹

theorem bounds (n : ℕ) : 0 ≤ chance n ∧ 0 ≤ 1 - chance n :=
  ⟨by unfold chance; positivity,
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩

theorem vanishing : Tendsto chance atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
    tendsto_natCast_atTop_atTop)

def scaled (p : ℝ) : H →ₗ[ℂ] H := (Real.sqrt p : ℂ) • LinearMap.id

theorem scaled_norm {p : ℝ} (hp : 0 ≤ p) (ψ : H) :
    ‖scaled p ψ‖ ^ 2 = p * ‖ψ‖ ^ 2 := by
  simp [scaled,norm_smul,mul_pow,Real.sq_sqrt hp]

theorem scaled_inner {p : ℝ} (hp : 0 ≤ p) (ψ χ x y : H) :
    ⟪x,scaled p ψ⟫_ℂ * ⟪scaled p χ,y⟫_ℂ = p * (⟪x,ψ⟫_ℂ * ⟪χ,y⟫_ℂ) := by
  have he : (Real.sqrt p : ℂ) ^ 2 = p := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp]
  simp only [scaled,LinearMap.smul_apply,LinearMap.id_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]
  linear_combination (⟪x,ψ⟫_ℂ * ⟪χ,y⟫_ℂ) * he

/-- One inaccessible record of cost n+1 with probability 1/(n+1).
This example tests an inference about limits, without any gravity. -/
def record (n : ℕ) : Emission H H Unit where
  empty := scaled (1 - chance n)
  branch _ := scaled (chance n)
  cost _ := (n : ℝ) + 1
  nonneg _ := by positivity
  remnants := Finset.univ
  balance := by
    intro ψ
    rw [Fintype.sum_unique,scaled_norm (bounds n).1,scaled_norm (bounds n).2]
    ring

theorem identity (n : ℕ) (ψ χ x y : H) :
    (record n).radiation ψ χ x y = ⟪x,ψ⟫_ℂ * ⟪χ,y⟫_ℂ := by
  simp only [Emission.radiation,Emission.clean,record,Fintype.sum_unique,
    scaled_inner (bounds n).1,scaled_inner (bounds n).2,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem probability (ψ : H) : Tendsto (fun n => (record n).remnant ψ) atTop (𝓝 0) := by
  simp only [Emission.remnant,record,Fintype.sum_unique,scaled_norm (bounds _).1]
  simpa using vanishing.mul_const (‖ψ‖ ^ 2)

theorem energy (n : ℕ) (ψ : H) : (record n).residual ψ = ‖ψ‖ ^ 2 := by
  simp only [Emission.residual,record,Fintype.sum_unique,scaled_norm (bounds _).1]
  rw [← mul_assoc,chance,mul_inv_cancel₀ (by positivity),one_mul]

theorem capped (ψ : H) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => cap (record n) ψ R) atTop (𝓝 0) := by
  have ht := (probability ψ).const_mul R
  rw [mul_zero] at ht
  refine tendsto_const_nhds.squeeze ht (fun n => (cap_bounds _ _ R hR).1) ?_
  intro n
  simp only [cap,Emission.remnant,record,Fintype.sum_unique]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)

/-- The total energy readings are exactly constant and all bounded
costs converge, but no cap captures even half the missing energy. -/
theorem escapes (ψ : H) (hu : ‖ψ‖ = 1) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n in atTop, cap (record n) ψ R + 1/2 < (record n).residual ψ := by
  filter_upwards [(capped ψ hR).eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with n hn
  rw [energy,hu,one_pow]
  linarith

end
end FromAxioms.EvaporationAccounting.Rare
