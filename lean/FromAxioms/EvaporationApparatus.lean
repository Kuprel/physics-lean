import FromAxioms.EvaporationSource

/-!
# Distinguishable inputs and a local object detector

The source is measured in the distant past. A localized-object
projection must be approximable by bounded-region experiments,
and it must be quiet on incident inputs in the distant past.
These conditions leave open the late result on every trial.
-/

namespace FromAxioms.EvaporationApparatus
open Filter EvaporationInput EvaporationCollapse EvaporationSource EvaporationField
open EvaporationGeometry EvaporationOrder EvaporationDynamics
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {S : Setup H K J}

/-- A source is specified separately from the radiation port.
The calibration compares actual matrix elements of incident pulses. -/
structure Source (F : Family H) where
  particle : Type
  space : Type
  [pn : NormedAddCommGroup particle]
  [pi : InnerProductSpace ℂ particle]
  [pc : CompleteSpace particle]
  [sn : NormedAddCommGroup space]
  [si : InnerProductSpace ℂ space]
  [sc : CompleteSpace space]
  lab : Laboratory F particle space

attribute [instance] Source.pn Source.pi Source.pc Source.sn Source.si Source.sc

def Sourced (S : Setup H K J) : Prop := ∃ B : Source S.F, Laboratory.Matches (S := S) B.lab

theorem sourced {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {B : Laboratory S.F E X} (h : B.Matches) : Sourced S :=
  ⟨{ particle := E, space := X, lab := B },h⟩

theorem Sourced.visible (h : Sourced S) (ha : S.Admissible) : Visible S := by
  obtain ⟨B,hm⟩ := h
  exact hm.visible ha

/-- Symmetry holds on arbitrary superpositions at every cutoff. -/
def Symmetric (O : Probes K J) : Prop :=
  ∀ n y i j, O.metric n y i j = O.metric n y j i

def inside (R : ℝ) (y : Spatial) := ∑ i, y i ^ 2 ≤ R ^ 2

/-- A finite field measurement supported within a bounded spatial
region and a bounded interval about the observation time. -/
def Near (R : ℝ) : Test → Prop
  | .identity => True
  | .weyl f => HasCompactSupport f.val ∧
      ∀ p ∈ tsupport f.val, |p 0| ≤ R ∧ inside R (space p)
  | .metric y _ _ | .stress y _ _ => inside R y
  | .add a b | .mul a b => Near R a ∧ Near R b
  | .scale _ a | .adjoint a => Near R a

/-- The local approximation is fixed before taking the cutoff away,
and its error bound holds on every normalized microscopic state. -/
def Approximates (S : Setup H K J) (ε : ℝ) (a : Test) : Prop :=
  (∃ R : ℝ, 0 < R ∧ Near R a) ∧
    ∀ᶠ n : ℕ in atTop, ‖a.operator S.O n - S.inventory.localized n‖ ≤ ε

def Local (S : Setup H K J) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Test, Approximates S ε a

/-- There is no object at the center of the incoming experiment in
the remote past. No condition on the late response occurs here. -/
def Quiet (S : Setup H K J) : Prop :=
  ∀ ψ, Tendsto (fun z => ‖S.inventory.localized z.1 (incident S z ψ)‖)
    Procedure.cutoffFirst.tail (𝓝 0)

structure Calibrated (S : Setup H K J) : Prop where
  source : Sourced S
  symmetric : Symmetric S.O
  local_test : Local S
  quiet : Quiet S

theorem Calibrated.visible (h : Calibrated S) (ha : S.Admissible) : Visible S :=
  h.source.visible ha

theorem contraction (h : S.Calibrated) (n : ℕ) (x : EvaporationReadout.Total K (J n)) :
    ‖S.inventory.localized n x‖ ≤ ‖x‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  cases i with
  | none => rw [(h n x).1,norm_zero,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
  | some j =>
    rw [((h n x).2.2 j).1]
    split
    · exact le_rfl
    · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _

/-- The test can equivalently use preparations evolved backwards
by the microscopic Hamiltonian. -/
theorem quiet_iff (h : S.Admissible) :
    Quiet S ↔ ∀ ψ, Tendsto (fun z => ‖S.inventory.localized z.1 (actual S z ψ)‖)
      Procedure.cutoffFirst.tail (𝓝 0) := by
  have hd (ψ : H) : Tendsto (fun z => ‖S.inventory.localized z.1 (actual S z ψ)‖ -
      ‖S.inventory.localized z.1 (incident S z ψ)‖) Procedure.cutoffFirst.tail (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_const_nhds.squeeze (agrees h.past ψ) (fun _ => norm_nonneg _) fun z => ?_
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans
      (by rw [← map_sub]; exact contraction h.records _ _)
  constructor
  · intro hi ψ
    simpa only [sub_add_cancel,zero_add] using (hd ψ).add (hi ψ)
  · intro ha ψ
    simpa only [sub_sub_cancel,sub_zero] using (ha ψ).sub (hd ψ)

theorem reading_error {a : Test} {ε : ℝ} (h : Approximates S ε a)
    {ψ : H} (hu : ‖ψ‖ = 1) :
    ∀ᶠ z in Procedure.cutoffFirst.tail,
      |‖a.operator S.O z.1 (S.D.history z.1 z.2 ψ)‖ -
        ‖S.inventory.localized z.1 (S.D.history z.1 z.2 ψ)‖| ≤ ε := by
  filter_upwards [Procedure.cutoffFirst.resolution.eventually h.2] with z hz
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by
    rw [LinearIsometry.norm_map,hu,mul_one]
    exact hz)

/-- The amplitude of a fixed finite local field test can be made
arbitrarily small while it approximates the object detector. -/
def Clear (S : Setup H K J) (ψ : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a, Approximates S ε a ∧
    ∀ᶠ z in Procedure.cutoffFirst.tail, ‖a.operator S.O z.1 (S.D.history z.1 z.2 ψ)‖ ≤ ε

theorem clear_iff (h : S.Calibrated) (hl : Local S) {ψ : H} (hu : ‖ψ‖ = 1) :
    Clear S ψ ↔ Tendsto (fun z => (S.D.emission z).remnant ψ)
      Procedure.cutoffFirst.tail (𝓝 0) := by
  let p (z : Sample) := ‖S.inventory.localized z.1 (S.D.history z.1 z.2 ψ)‖
  have hp (z) : (S.D.emission z).remnant ψ = p z ^ 2 :=
    (h.local_probability z.1 z.2 ψ).symm
  have hn (z) : 0 ≤ p z := norm_nonneg _
  simp_rw [hp]
  constructor
  · intro hc
    have ht : Tendsto p Procedure.cutoffFirst.tail (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨a,ha,he⟩ := hc (ε / 3) (by positivity)
      filter_upwards [reading_error ha hu,he] with z hx hy
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn z)]
      dsimp only [p]
      linarith [(abs_le.mp hx).1]
    simpa only [zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  · intro ht ε hε
    obtain ⟨a,ha⟩ := hl (ε/2) (half_pos hε)
    have hi := ht.sqrt
    simp only [Real.sqrt_sq (hn _),Real.sqrt_zero] at hi
    refine ⟨a,⟨ha.1,ha.2.mono fun n hn => hn.trans (half_le_self hε.le)⟩,?_⟩
    filter_upwards [reading_error ha hu,hi.eventually (gt_mem_nhds (half_pos hε))] with z hx hy
    change p z < ε/2 at hy
    dsimp only [p] at hy
    linarith [(abs_le.mp hx).2]

end
end FromAxioms.EvaporationApparatus
