import FromAxioms.EvaporationPurity
import FromAxioms.EvaporationOperators
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Reconstructing the limiting channel from regulated observations

The criteria in this module refer to arbitrary fixed Hilbert spaces and
any specified nontrivial filter. Construction of the joint amplitudes
and justification of the physical limit are separate obligations.
-/

namespace FromAxioms.EvaporationScattering
open Filter EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {ι : Type} (b : HilbertBasis ι ℂ K)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K)
    (remnant : H → ℝ) (Φ : H → H → K → K → ℂ)

/-- Recover the properties of the limiting kernel from regulated data.
The norm bound can depend on the input pair and the fixed test vector.
It must be uniform in the regulator for a sufficiently late tail. -/
theorem channel_of_limit {α : Type} {L : Filter α} [L.NeBot]
    {F : α → H → H → K → K → ℂ} (h : MatrixLimit L F Φ)
    (hc : ∀ᶠ n in L, Channel (F n))
    (hb : ∀ ψ χ y, ∃ C : ℝ, ∀ᶠ n in L, ∀ x, ‖F n ψ χ x y‖ ≤ C * ‖x‖) :
    Channel Φ := by
  have adj (ψ χ : H) (x y : K) : Φ χ ψ y x = conj (Φ ψ χ x y) := by
    apply tendsto_nhds_unique_of_eventuallyEq (h χ ψ y x)
      ((Complex.continuous_conj.tendsto _).comp (h ψ χ x y))
    exact hc.mono fun _ hn => hn.adjoint ψ χ x y
  refine ⟨?_, adj, fun ψ x => ?_⟩
  · intro χ y
    have column (ψ : H) : ∃ z : K, ∀ x, ⟪z, x⟫_ℂ = Φ χ ψ y x := by
      let g : K →ₗ[ℂ] ℂ := {
        toFun := fun x => Φ χ ψ y x
        map_add' := by
          intro x v
          apply tendsto_nhds_unique_of_eventuallyEq (h χ ψ y (x + v))
            ((h χ ψ y x).add (h χ ψ y v))
          filter_upwards [hc] with n hn
          obtain ⟨A, hA⟩ := hn.columns χ y
          simp only [hn.adjoint ψ χ _ y, hA, inner_add_left, map_add]
        map_smul' := by
          intro c x
          change Φ χ ψ y (c • x) = c * Φ χ ψ y x
          apply tendsto_nhds_unique_of_eventuallyEq (h χ ψ y (c • x))
            ((h χ ψ y x).const_mul c)
          filter_upwards [hc] with n hn
          obtain ⟨A, hA⟩ := hn.columns χ y
          simp only [hn.adjoint ψ χ _ y, hA, inner_smul_left, map_mul, starRingEnd_self_apply]
      }
      obtain ⟨C, bound⟩ := hb ψ χ y
      have hnorm (x : K) : ‖g x‖ ≤ C * ‖x‖ := by
        change ‖Φ χ ψ y x‖ ≤ _
        rw [adj, Complex.norm_conj]
        exact le_of_tendsto (h ψ χ x y).norm (bound.mono fun _ hn => hn x)
      exact ⟨(InnerProductSpace.toDual ℂ K).symm (g.mkContinuous C hnorm),
        fun _ => InnerProductSpace.toDual_symm_apply⟩
    choose A hA using column
    have he (ψ : H) (x : K) : Φ ψ χ x y = ⟪x, A ψ⟫_ℂ := by
      rw [adj χ ψ y x, ← hA, inner_conj_symm]
    refine ⟨{ toFun := A, map_add' := ?_, map_smul' := ?_ }, he⟩
    · intro a d
      apply ext_inner_left ℂ
      intro x
      rw [inner_add_right, ← he, ← he, ← he]
      apply tendsto_nhds_unique_of_eventuallyEq (h (a + d) χ x y)
        ((h a χ x y).add (h d χ x y))
      filter_upwards [hc] with n hn
      obtain ⟨B, hB⟩ := hn.columns χ y
      rw [hB, hB, hB, map_add, inner_add_right]
    · intro c a
      change A (c • a) = c • A a
      apply ext_inner_left ℂ
      intro x
      rw [inner_smul_right, ← he, ← he]
      apply tendsto_nhds_unique_of_eventuallyEq (h (c • a) χ x y)
        ((h a χ x y).const_mul c)
      filter_upwards [hc] with n hn
      obtain ⟨B, hB⟩ := hn.columns χ y
      rw [hB, hB, map_smul, inner_smul_right]
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h ψ ψ x x))
      (hc.mono fun _ hn => hn.positive ψ x)

theorem scattering_limit [Nontrivial H] {α : Type} {L : Filter α} [L.NeBot]
    (F : α → H → H → K → K → ℂ) (r : α → H → ℝ)
    (h : MatrixLimit L F Φ) (hc : ∀ᶠ n in L, Channel (F n))
    (hb : ∀ ψ χ y, ∃ C : ℝ, ∀ᶠ n in L, ∀ x, ‖F n ψ χ x y‖ ≤ C * ‖x‖)
    (hr : ∀ ψ, Tendsto (fun n => r n ψ) L (𝓝 (remnant ψ))) :
    Scatters U W remnant Φ ↔
      (∀ ψ, ‖ψ‖ = 1 → Tendsto (fun n => r n ψ) L (𝓝 0)) ∧
      TraceWindows b L F ∧
      (∀ ψ χ x y a z, Tendsto (fun n =>
        F n ψ χ x y * F n a a z z - F n ψ a x z * F n a χ z y) L (𝓝 0)) ∧
      (∀ t ψ χ x y, Tendsto (fun n =>
        F n (U t ψ) χ (W t x) y - F n ψ χ x y) L (𝓝 0)) :=
  limit_criterion b U W h (channel_of_limit Φ h hc hb) hr

open FromAxioms.EvaporationRecords in
/-- In a joint model with convergent matrix elements, this is an exact
test. The common hidden state may vary with the cutoff and need not be
the empty state. Probability in the radiation must still be tight. -/
theorem scattering_iff_common [Nontrivial H] {α : Type} {L : Filter α} [L.NeBot]
    {J : α → Type} [∀ n, Fintype (J n)] (S : ∀ n, Emission H K (J n))
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ) :
    Scatters U W remnant Φ ↔
      (∀ ψ, ‖ψ‖ = 1 → remnant ψ = 0) ∧ TraceWindows b L (fun n => (S n).radiation) ∧
      CommonRay L S ∧ Energy U W Φ := by
  have hc := channel_of_limit Φ hf (.of_forall fun n => (S n).radiation_channel)
    (fun ψ χ y => ⟨‖ψ‖ * (‖χ‖ * ‖y‖), .of_forall fun n x => (S n).radiation_bound ψ χ x y⟩)
  constructor
  · intro h
    obtain ⟨ht, _, he⟩ := necessary b U W remnant Φ h
    obtain ⟨hr, V, _, hV⟩ := h
    exact ⟨hr, (trace_windows b hf).mp ht, common_of_isometry V hf hV, he⟩
  · rintro ⟨hr, ht, hu, he⟩
    exact (criterion b U W remnant Φ hc).mpr
      ⟨hr, (trace_windows b hf).mpr ht, minors_of_common hf hu, he⟩

open FromAxioms.EvaporationRecords in
/-- The purity of radiation together with a two-level reference suffices
when tested against one fixed nonzero input and every variable input.
The output is never renormalized. This recovers trace as well as coherence. -/
theorem scattering_iff_pure [Nontrivial H] {α : Type} {L : Filter α} [L.NeBot]
    {J : α → Type} [∀ n, Fintype (J n)] (S : ∀ n, Emission H K (J n))
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ) (a : H) (ha : a ≠ 0) :
    Scatters U W remnant Φ ↔
      (∀ ψ, ‖ψ‖ = 1 → remnant ψ = 0) ∧ PureWithQubit b Φ a ∧ Energy U W Φ := by
  constructor
  · intro h
    obtain ⟨ht, _, he⟩ := necessary b U W remnant Φ h
    obtain ⟨hr, V, _, hV⟩ := h
    exact ⟨hr, Purity.pure_of_isometry b V hV ht a, he⟩
  · rintro ⟨hr, hp, he⟩
    exact (scattering_iff_common b U W remnant Φ S hf).mpr
      ⟨hr, (trace_windows b hf).mp (Purity.trace b hf hp), Purity.common b hf ha hp, he⟩

open FromAxioms.EvaporationRecords in
omit [CompleteSpace K] in
/-- An energy gap independent of the regulator would suffice. A gap
shrinking to zero is not enough, as CheckEvaporationRecords.lean shows. -/
theorem gap_controls_soft {α : Type} {L : Filter α}
    {J : α → Type} [∀ n, Fintype (J n)] (S : ∀ n, Emission H K (J n))
    {g : ℝ} (hg : 0 < g) (gap : ∀ᶠ n in L, ∀ j, g ≤ (S n).cost j) :
    SoftControl L S := by
  intro ψ ε hε
  refine ⟨g, hg, ?_⟩
  filter_upwards [gap] with n hn
  simpa [Emission.soft, fun j => not_lt.mpr (hn j)] using hε

open FromAxioms.EvaporationRecords in
/-- A sufficient condition on a regulated joint evolution. Neither phase
preservation of the reduced channel nor absence of remnants is assumed.
The hidden sector, energy control and limiting data are physical inputs. -/
theorem scattering_of_emission [Nontrivial H] {α : Type} {L : Filter α} [L.NeBot]
    {J : α → Type} [∀ n, Fintype (J n)] (S : ∀ n, Emission H K (J n))
    (he : ∀ ψ, Tendsto (fun n => (S n).residual ψ) L (𝓝 0))
    (hs : SoftControl L S)
    (ht : ∀ᶠ n in L, ∀ t ψ, (S n).empty (U t ψ) = W t ((S n).empty ψ))
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (hw : TraceWindows b L (fun n => (S n).radiation))
    (hr : ∀ ψ, Tendsto (fun n => (S n).remnant ψ) L (𝓝 (remnant ψ))) :
    Scatters U W remnant Φ := by
  have hp := (soft_iff he).mp hs
  have hv := vacuum_limit hp hf
  have hc := channel_of_limit Φ hv (.of_forall fun n => (S n).clean_channel)
    (fun ψ χ y => ⟨‖ψ‖ * (‖χ‖ * ‖y‖), .of_forall fun n x => (S n).clean_bound ψ χ x y⟩)
  apply (criterion b U W remnant Φ hc).mpr
  refine ⟨fun ψ _ => tendsto_nhds_unique (hr ψ) (remnant_zero hp ψ),
    (trace_windows b hf).mpr hw, ?_, ?_⟩
  · intro ψ χ x y a z
    apply tendsto_nhds_unique_of_eventuallyEq ((hv ψ χ x y).mul (hv a a z z))
      ((hv ψ a x z).mul (hv a χ z y))
    filter_upwards with n
    unfold Emission.clean
    ring
  · intro t ψ χ x y
    apply tendsto_nhds_unique_of_eventuallyEq (hv (U t ψ) χ (W t x) y) (hv ψ χ x y)
    filter_upwards [ht] with n hn
    rw [Emission.clean, Emission.clean, hn, LinearIsometryEquiv.inner_map_map]

end
end FromAxioms.EvaporationScattering

/-!
## Testing the full operator statement entirely on regulated data

Neither a limiting channel nor a candidate scattering isometry occurs
in the tests. Finite radiation windows are fixed before the physical
limit. Their size may then grow without a uniform bound.
-/

namespace FromAxioms.EvaporationTests
open Filter EvaporationEndpoint EvaporationRecords EvaporationOperators EvaporationScattering
open scoped Topology InnerProductSpace
noncomputable section

variable {α ι : Type} {L : Filter α} [L.NeBot]

/-- A finite readout is computed at fixed window in an inner limit.
The accuracy needed in that limit may depend on the finite window. -/
def Windows (L : Filter α) (f : Finset ι → α → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ᶠ n in L, dist (f s n) c < ε

theorem windows_iff {g : Finset ι → ℝ} {f : Finset ι → α → ℝ} {c : ℝ}
    (h : ∀ s, Tendsto (f s) L (𝓝 (g s))) :
    Windows L f c ↔ Tendsto g atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro hw ε hε
    filter_upwards [hw (ε/2) (half_pos hε)] with s hs
    exact lt_of_le_of_lt (le_of_tendsto ((h s).dist tendsto_const_nhds)
      (hs.mono fun _ hx => hx.le)) (half_lt_self hε)
  · intro ht ε hε
    filter_upwards [ht ε hε] with s hs
    exact ((h s).dist tendsto_const_nhds).eventually (gt_mem_nhds hs)

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {J : α → Type} [∀ n, Fintype (J n)] (S : ∀ n, Emission H K (J n))
    (b : HilbertBasis ι ℂ K) (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K)

def KernelCauchy (L : Filter α) (S : ∀ n, Emission H K (J n)) : Prop :=
  ∀ ψ χ x y, Cauchy (map (fun n => (S n).radiation ψ χ x y) L)

/-- Only used under KernelCauchy, which proves this value is a limit. -/
def kernel (L : Filter α) (S : ∀ n, Emission H K (J n)) (ψ χ : H) (x y : K) :=
  L.limUnder (fun n => (S n).radiation ψ χ x y)

theorem matrix (hc : KernelCauchy L S) :
    MatrixLimit L (fun n => (S n).radiation) (kernel L S) := by
  intro ψ χ x y
  exact tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (hc ψ χ x y))

def NoRemnant (L : Filter α) (S : ∀ n, Emission H K (J n)) : Prop :=
  ∀ ψ, ‖ψ‖ = 1 → Tendsto (fun n => (S n).remnant ψ) L (𝓝 0)

/-- No division by output probability, including when a cutoff discards modes. -/
def QubitWindows (L : Filter α) (S : ∀ n, Emission H K (J n))
    (b : HilbertBasis ι ℂ K) (a : H) : Prop :=
  ∀ ψ, Windows L (fun s n => qubitPurity b (S n).radiation ψ a s)
    ((‖ψ‖ ^ 2 + ‖a‖ ^ 2) ^ 2)

def PhaseTest (L : Filter α) (S : ∀ n, Emission H K (J n))
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K) : Prop :=
  ∀ t ψ χ x y, Tendsto (fun n =>
    (S n).radiation (U t ψ) χ (W t x) y - (S n).radiation ψ χ x y) L (𝓝 0)

variable {S} {Φ : H → H → K → K → ℂ}

omit [L.NeBot] in
theorem purity_window_limit (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (a ψ : H) (s : Finset ι) :
    Tendsto (fun n => qubitPurity b (S n).radiation ψ a s) L (𝓝 (qubitPurity b Φ ψ a s)) := by
  have block (x y : H) : Tendsto (fun n => blockSquare b (S n).radiation x y s) L
      (𝓝 (blockSquare b Φ x y s)) :=
    tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ =>
      (hf x y (b i) (b j)).norm.pow 2
  exact (((block ψ ψ).add (block ψ a)).add (block a ψ)).add (block a a)

theorem qubit_iff (hf : MatrixLimit L (fun n => (S n).radiation) Φ) (a : H) :
    QubitWindows L S b a ↔ PureWithQubit b Φ a :=
  forall_congr' fun ψ => windows_iff (purity_window_limit b hf a ψ)

theorem phase_iff (hf : MatrixLimit L (fun n => (S n).radiation) Φ) :
    PhaseTest L S U W ↔ Energy U W Φ := by
  constructor
  · intro h t ψ χ x y
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hf (U t ψ) χ (W t x) y).sub
      (hf ψ χ x y)) (h t ψ χ x y))
  · intro h t ψ χ x y
    have ht := (hf (U t ψ) χ (W t x) y).sub (hf ψ χ x y)
    rw [h, sub_self] at ht
    exact ht

variable [CompleteSpace H] [CompleteSpace K]

/-- One energy-preserving isometry works for every density operator,
including any finite-dimensional reference. -/
def Recovers (L : Filter α) (S : ∀ n, Emission H K (J n))
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K) : Prop :=
  NoRemnant L S ∧
  ∃ V : H →ₗᵢ[ℂ] K, (∀ t ψ, V (U t ψ) = W t (V ψ)) ∧ AllReferences L S V

theorem recovers_iff_endpoint [Nontrivial H]
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ) {r : H → ℝ}
    (hr : ∀ ψ, ‖ψ‖ = 1 → Tendsto (fun n => (S n).remnant ψ) L (𝓝 (r ψ))) :
    Recovers L S U W ↔ Scatters U W r Φ := by
  have hn : NoRemnant L S ↔ ∀ ψ, ‖ψ‖ = 1 → r ψ = 0 := by
    refine ⟨fun h ψ hψ => tendsto_nhds_unique (hr ψ hψ) (h ψ hψ), ?_⟩
    intro h ψ hψ
    rw [← h ψ hψ]
    exact hr ψ hψ
  unfold Recovers Scatters
  simp_rw [hn, all_iff_kernel _ hf]

/-- A necessary and sufficient collection of tests involving only the
regulated amplitudes, a choice of nonzero anchor and the physical clocks. -/
theorem recovery_tests [Nontrivial H] (L : Filter α) [L.NeBot]
    (S : ∀ n, Emission H K (J n)) (a : H) (ha : a ≠ 0) :
    Recovers L S U W ↔ KernelCauchy L S ∧ NoRemnant L S ∧
      QubitWindows L S b a ∧ PhaseTest L S U W := by
  constructor
  · rintro ⟨hr, V, hv, h⟩
    have hf := matrix_of_all h
    have hsc : Scatters U W (fun _ => 0) (fun ψ χ x y => ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ) :=
      ⟨fun _ _ => rfl, V, hv, fun _ _ _ _ => rfl⟩
    obtain ⟨_, hp, he⟩ := (scattering_iff_pure b U W _ _ S hf a ha).mp hsc
    exact ⟨fun ψ χ x y => (hf ψ χ x y).cauchy_map, hr, (qubit_iff b hf a).mpr hp,
      (phase_iff U W hf).mpr he⟩
  · rintro ⟨hc, hr, hp, he⟩
    have hf := matrix S hc
    have hsc := (scattering_iff_pure b U W (fun _ => 0) _ S hf a ha).mpr
      ⟨fun _ _ => rfl, (qubit_iff b hf a).mp hp, (phase_iff U W hf).mp he⟩
    obtain ⟨_, V, hv, hV⟩ := hsc
    exact ⟨hr, V, hv, (all_iff_kernel V hf).mpr hV⟩

omit [CompleteSpace H] [CompleteSpace K] in
/-- The tests themselves rule out a loss of probability when the outgoing
basis has infinitely many modes below a fixed energy. -/
theorem trace_of_qubit (hc : KernelCauchy L S)
    {a : H} (hp : QubitWindows L S b a) :
    TraceWindows b L (fun n => (S n).radiation) := by
  have hf := matrix S hc
  exact (trace_windows b hf).mp (Purity.trace b hf ((qubit_iff b hf a).mp hp))

end
end FromAxioms.EvaporationTests
