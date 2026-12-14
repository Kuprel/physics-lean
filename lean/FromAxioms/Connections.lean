import FromAxioms.Ball
import FromAxioms.Continuity
import FromAxioms.Exchange
import FromAxioms.QuantumField
import FromAxioms.AdSSymmetry
import FromAxioms.Relativity
import FromAxioms.Gauge
import FromAxioms.Soft
import FromAxioms.QEDCoulomb
import FromAxioms.Bekenstein
import FromAxioms.AreaCapacity
import FromAxioms.Symmetries
import FromAxioms.Averaging
import FromAxioms.Uncertainty
import FromAxioms.Edge
import FromAxioms.Curvature
import FromAxioms.AntiDeSitter

/-!
# Connections between theorems on the proof map

The results below compose existing proofs. Each states the extra physical
conditions, if any, required at that step.
-/

namespace FromAxioms.Connections

open Real MeasureTheory

/-! ## From distinguishability to qubit dynamics -/

open scoped RealInnerProductSpace

/-- Perfectly separating two unknown states of the ball already determines
the odds everywhere. There is no need to assume a unit direction. -/
theorem separating_measurement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n s w : E) (α : ℝ) (hn : ‖n‖ ≤ 1) (hs : ‖s‖ ≤ 1) (range : Ball.IsMeasurement α w)
    (yes : α + ⟪w, n⟫ = 1) (no : α + ⟪w, s⟫ = 0) :
    ∀ r, α + ⟪w, r⟫ = (1 + ⟪n, r⟫) / 2 := by
  obtain ⟨rfl, unit⟩ := (Ball.distinguishable_iff n s hn hs).mp ⟨α, w, range, yes, no⟩
  exact Ball.born_rule_on_the_ball n w α unit range yes no

/-- The measurement just derived agrees with the two by two trace rule. -/
theorem trace_of_separating_measurement (n s w : EuclideanSpace ℝ (Fin 3))
    (α : ℝ) (hn : ‖n‖ ≤ 1) (hs : ‖s‖ ≤ 1) (range : Ball.IsMeasurement α w)
    (yes : α + ⟪w, n⟫ = 1) (no : α + ⟪w, s⟫ = 0) (r : EuclideanSpace ℝ (Fin 3)) :
    (Qubit.ρ (n 0) (n 1) (n 2) * Qubit.ρ (r 0) (r 1) (r 2)).trace =
      ((α + ⟪w, r⟫ : ℝ) : ℂ) := by
  rw [Qubit.born_rule, separating_measurement n s w α hn hs range yes no]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

theorem qubit_generator :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian ∧
      ∀ t i j, HasDerivAt (fun s => Qubit.U s i j) ((-(Complex.I • H) * Qubit.U t) i j) t := by
  apply Continuity.schrodinger_for_matrices Qubit.U Qubit.U_add Qubit.U_unitary
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.U] <;> fun_prop

/-- Splitting an amplitude under the actual swap forces its negative part
to vanish on the diagonal. -/
theorem exchange_exclusion {α : Type*} (ψ : α → α → ℂ) :
    ∃ f g : α → α → ℂ, ψ = f + g ∧ (∀ a b, f a b = f b a) ∧
      (∀ a b, g a b = -g b a) ∧ ∀ a, g a a = 0 := by
  let swap : (α → α → ℂ) →ₗ[ℂ] (α → α → ℂ) :=
    { toFun := fun u a b => u b a, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  obtain ⟨⟨f, g⟩, ⟨hf, hg, sum⟩, _⟩ := Exchange.symmetric_antisymmetric swap rfl ψ
  have anti : ∀ a b, g a b = -g b a := fun a b => congrFun (congrFun hg b) a
  exact ⟨f, g, sum, fun a b => congrFun (congrFun hf b) a, anti,
    Exchange.pauli_exclusion g anti⟩

/-- Two creation operators tested by any linear amplitude give the same
exclusion rule as a two-particle wavefunction. -/
theorem exclusion_in_amplitudes {M R : Type*} [Ring R] [Algebra ℂ R]
    (cd : M → R) (hdd : ∀ k l, cd k * cd l + cd l * cd k = 0) (f : R →ₗ[ℂ] ℂ) :
    ∀ k, f (cd k * cd k) = 0 := by
  apply Exchange.pauli_exclusion (fun k l => f (cd k * cd l))
  intro k l
  rw [QuantumField.fermi_exchange cd hdd k l, map_neg]

/-! ## A common speed from bounded frame velocities -/

open Relativity

/-- In the Galilean case any allowed positive speed can be added repeatedly.
A bound on accessible frame velocities therefore selects the Lorentz branch.
Connecting a signal speed to this bound on frames is a physical premise. -/
theorem bounded_frames (F : Frames) (h : F.Relativity)
    (hpos : ∀ v ∈ F.Vel, 0 < F.A v) (bounded : BddAbove F.Vel) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ F.Vel, |v| < c ∧
      F.C v = -(v / c ^ 2) * F.A v ∧ (v + c) / (1 + v * c / c ^ 2) = c := by
  rcases galileo_or_einstein F h hpos with gal | ⟨c, hc, lor⟩
  · obtain ⟨v, hv, hn⟩ := h.exists_ne
    have ha : |v| ∈ F.Vel := by
      rcases le_total 0 v with hp | hp
      · rwa [abs_of_nonneg hp]
      · rw [abs_of_nonpos hp]
        exact h.neg_mem _ hv
    have hK : ∀ u ∈ F.Vel, F.C u = -(0 : ℝ) * u * F.A u := by
      intro u hu
      simp [(gal u hu).2.1]
    have smaller : sSup F.Vel ≤ sSup F.Vel - |v| := by
      refine csSup_le ⟨v, hv⟩ fun u hu => ?_
      obtain ⟨w, hw, hm⟩ := h.comp u hu _ ha
      have add := velocity_addition F h 0 hK hu ha hm
      simp only [zero_mul, add_zero, mul_one] at add
      rw [le_sub_iff_add_le, ← add]
      exact le_csSup bounded hw
    linarith [abs_pos.mpr hn]
  · refine ⟨c, hc, fun v hv => ?_⟩
    obtain ⟨hv', _, hC, _⟩ := lor v hv
    exact ⟨hv', hC, light_speed_invariant c v hc.ne' (by linarith [(abs_lt.mp hv').1])⟩

/-! ## From the pole and frame calculations to the restrictions on charges -/

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- Test the actual sum of scalar pole terms against a transverse shift. -/
theorem charge_from_poles (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (s e m : ι → ℝ) (p : ι → V) (q ε : V) (hs : ∀ n, s n = 1 ∨ s n = -1)
    (hp : ∀ n, B (p n) (p n) = -m n ^ 2) (hq : B q q = 0) (hε : B q ε = 0)
    (hne : ∀ n, B (p n) q ≠ 0) :
    let poles := fun u => ∑ n, e n * B (p n + (p n + s n • q)) u /
      (B (p n + s n • q) (p n + s n • q) + m n ^ 2)
    (∀ c : ℝ, poles (ε + c • q) = poles ε) ↔ ∑ n, s n * e n = 0 := by
  dsimp only
  have calcPole := Soft.soft1_from_poles B hB s e m p q
  constructor
  · intro h
    have step := h 1
    rw [calcPole _ hs hp hq (by simp [hq, hε]), calcPole _ hs hp hq hε,
      Forces.soft1_shift B s e p q hne] at step
    linarith
  · intro h c
    rw [calcPole _ hs hp hq (by simp [map_add, map_smul, hq, hε]), calcPole _ hs hp hq hε]
    exact (Forces.charge_conservation B s e p q hne).mpr h ε c

open HigherSpin

/-- Frame changes act on momenta while the polarization label is fixed. -/
def SameInEveryFrame (j : ℕ) (w : ι → ℂ) : Prop :=
  ∀ (a b : ℝ) (p : ι → Fin 4 → ℂ),
    soft j w (fun n => Gauge.act (Gauge.shiftFrame a b) (p n)) qUp pol = soft j w p qUp pol

theorem charge_from_frames (w : ι → ℂ) (frames : SameInEveryFrame 1 w)
    (p : ι → Fin 4 → ℂ) (hq : ∀ n, mink (p n) qUp ≠ 0) : ∑ n, w n = 0 :=
  (spin_one_charge_conservation w p qUp pol hq).mp
    ((Gauge.soft_frame_invariance_iff 1 w).mp frames p)

theorem equal_couplings_from_frames (ga gb : ℂ)
    (frames : SameInEveryFrame 2 (weights ga gb)) : ga = gb :=
  (spin_two_equivalence_principle 1 1 1 (π / 2) ga gb one_pos one_pos one_ne_zero
    (by simp)).mp ((Gauge.soft_frame_invariance_iff 2 _).mp frames _)

theorem higher_spin_from_frames (j : ℕ) (hj : 3 ≤ j) (ga gb : ℂ)
    (frames : SameInEveryFrame j (weights ga gb)) : ga = 0 ∧ gb = 0 :=
  (no_force_of_spin_three_or_more 1 1 1 (π / 2) ga gb one_pos one_pos one_ne_zero
    (by simp) j hj).mp ((Gauge.soft_frame_invariance_iff j _).mp frames _)

/-! ## From the classified equations to their waves -/

section Waves
open Forces

theorem conserved_light_wave (a b : ℝ) (ha : a ≠ 0)
    (cons : ∀ k A : Fin 4 → ℝ, ∑ μ, sgn μ * k μ * candidate1 a b k A μ = 0)
    (k A : Fin 4 → ℝ) (vac : ∀ μ, candidate1 a b k A μ = 0)
    (field : ∃ μ ν, k μ * A ν - k ν * A μ ≠ 0) : ksq k = 0 := by
  have hb := (maxwell_unique a b).mp cons
  subst b
  refine light_travels_at_top_speed k A (fun μ => ?_) field
  apply (mul_eq_zero.mp (show a * candidate1 1 (-1) k A μ = 0 from ?_)).resolve_left ha
  dsimp [candidate1] at vac ⊢
  linear_combination vac μ

theorem conserved_gravity_wave (a b c d e : ℝ) (ha : a ≠ 0)
    (cons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0)
    (gauge : ∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0)
    (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (symm : ∀ μ ν, h μ ν = h ν μ)
    (vac : ∀ μ ν, candidate a b c d e k h μ ν = 0)
    (curv : ∃ μ ν ρ σ, riemann k h μ ν ρ σ ≠ 0) : ksq k = 0 := by
  refine ripples_travel_at_top_speed k h symm (fun μ ν => ?_) curv
  have hz := (only_einstein a b c d e cons gauge k h symm μ ν).symm.trans (vac μ ν)
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero ha)

end Waves

open QuantumField in
/-- Obtain the positive frequency from the equation before taking its slow limit. -/
theorem slow_limit_from_field (m k ω t x : ℝ) (hm : 0 < m) (hω : 0 ≤ ω)
    (waveEq : second (fun u => wave k ω u x) t =
      second (wave k ω t) x - (m : ℂ) ^ 2 * wave k ω t x) :
    ‖schrodingerResidual m (fun u y => QuantumField.phase (m * u) * wave k ω u y) t x‖
      ≤ k ^ 4 / (8 * m ^ 3) := by
  have h := (klein_gordon_plane_wave m k ω t x).mp waveEq
  have hs : √(m ^ 2 + k ^ 2) = ω := by rw [← h, sqrt_sq hω]
  exact hs ▸ slow_quantum_obeys_schrodinger m k t x hm

/-! ## The strength measured from the force -/

open QEDCoulomb

/-- The radial force times distance, in units of ℏc/r, gives α. -/
theorem alpha_from_force (e ℏ c ε : ℝ) (x : Space) (hx : x ≠ 0) :
    ⟪-gradient (potential e e ε) x, x⟫ / (ℏ * c / ‖x‖) = alpha e ℏ c ε := by
  rw [← alpha_eq_ratio e ℏ c ε x hx, coulomb_force _ _ _ x hx,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  congr 1
  have hn := norm_ne_zero_iff.mpr hx
  unfold potential
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

/-! ## Horizon thermodynamics -/

/-- The KMS period and a postulated local horizon entropy density give
Jacobson's heat coefficient. This does not derive the density from H. -/
theorem heat_from_period (G ℏ c kB a : ℝ) (hG : 0 < G) (hh : 0 < ℏ)
    (hc : 0 < c) (hk : 0 < kB) (ha : a ≠ 0) :
    Unruh.kmsTemperature ℏ kB (2 * π * c / a) * (kB / (4 * (G * ℏ / c ^ 3))) =
      a * c ^ 2 / (8 * π * G) := by
  rw [Unruh.unruh_temperature _ _ _ _ hc.ne' ha hk.ne']
  exact Horizon.heat_per_area G ℏ c kB a hG hh hc hk

/-- Use the temperature obtained from the horizon period in the first law.
Among area-proportional entropies the coefficient must be one quarter. -/
theorem quarter_from_period (G ℏ c kB η : ℝ) (hG : 0 < G) (hh : 0 < ℏ)
    (hc : 0 < c) (hk : 0 < kB) :
    (∀ M > 0, HasDerivAt (fun m => η * (4 * Scales.entropy G ℏ c kB m))
      (c ^ 2 / Unruh.kmsTemperature ℏ kB
        (2 * π * c / Unruh.surfaceGravity c (2 * G * M / c ^ 2))) M) ↔ η = 1 / 4 := by
  rw [← Scales.quarter_is_forced G ℏ c kB hG hh hc hk η]
  exact forall_congr' fun M => forall_congr' fun hM => by
    rw [Unruh.hawking_temperature G ℏ c kB M hG hc hk hM]

open LightSheets Bekenstein

/-- If the focusing budget fits inside radius r, the Bekenstein width
estimate for two sheets gives the spherical area bound. Equality requires
both saturation of the width estimate and the gravitational radius. -/
theorem sphere_from_slab {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (outward inward : X → Beam) (P : X → ℝ → ℝ) (G ℏ r E S : ℝ)
    (hG : 0 < G) (hh : 0 < ℏ) (hr : 0 < r)
    (H : ∀ᵐ y ∂μ, Slab (outward y) G ℏ (2 * r) (P y))
    (K : ∀ᵐ y ∂μ, Slab (inward y) G ℏ (2 * r) (fun x => P y (2 * r - x)))
    (ho : Integrable (fun y => (outward y).entropy (2 * r)) μ)
    (hi : Integrable (fun y => (inward y).entropy (2 * r)) μ)
    (he : Integrable (fun y => ∫ x in 0..2 * r, P y x) μ)
    (hs : (∫ y, (outward y).entropy (2 * r) ∂μ) = S)
    (ht : (∫ y, (inward y).entropy (2 * r) ∂μ) = S)
    (energy : (∫ y, (∫ x in 0..2 * r, P y x) ∂μ) = E) (fits : 2 * G * E ≤ r) :
    S ≤ 4 * π * r ^ 2 / (4 * (G * ℏ)) ∧
      (S = 4 * π * r ^ 2 / (4 * (G * ℏ)) ↔ S = 2 * π * r * E / ℏ ∧ r = 2 * G * E) := by
  have width := bekenstein_bound μ outward inward P r hG hh H K ho hi he (hs.trans ht.symm)
  rw [hs, energy] at width
  have upper := Holography.bekenstein_le_area_bound_iff G ℏ 1 1 r E hG hh one_pos one_pos hr
  have eq := Holography.bekenstein_eq_area_bound_iff G ℏ 1 1 r E hG hh one_pos one_pos hr
  simp only [one_pow, one_mul, mul_one, div_one] at upper eq
  have le := upper.mpr fits
  refine ⟨width.trans le, ?_⟩
  constructor
  · intro full
    have h := le.antisymm (full ▸ width)
    exact ⟨full.trans h.symm, eq.mp h⟩
  · rintro ⟨hw, hrad⟩
    exact hw.trans (eq.mpr hrad)

/-! ## The actual outer horizon in the BTZ comparisons -/

open BTZ

variable {L G p q r : ℝ}

theorem cardy_at_outer_root (hL : 0 < L) (hG : 0 < G) (hp : 0 < p) (hq : |q| ≤ p)
    (hr : p ≤ r) (root : lapse L G (mass L G p q) (spin L G p q) r = 0) :
    cardy (Holography.brownHenneaux L G)
      ((mass L G p q * L + spin L G p q) / 2) ((mass L G p q * L - spin L G p q) / 2)
      = entropy G r := by
  have h := (horizons hL.ne' hG.ne' hp (hp.trans_le hr) q).mp root
  have eq : r = p := h.elim id fun e => le_antisymm (e.trans_le hq) hr
  rw [eq, rotating_cardy hL hG hq]

theorem transition_horizon (hL : 0 < L) (hG : 0 < G) {T : ℝ} (hT : 0 < T)
    (hr : 0 < r)
    (root : lapse L G (mass L G (equilibrium L T) 0) (spin L G (equilibrium L T) 0) r = 0)
    (cross : free L G T r = thermalAdS G) : r = L := by
  have hp : 0 < equilibrium L T := by unfold equilibrium; positivity
  rcases (horizons hL.ne' hG.ne' hp hr 0).mp root with eq | eq
  · rw [eq] at cross ⊢
    rw [(hawking_page hL hG hT.le).2.1.mp cross, crossing_radius hL]
  · simp at eq
    exact (hr.ne' eq).elim

/-! ## A compact symmetry group supplies the average -/

section SymmetryAverage

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open Symmetries

/-- The linear part of a reversible straight-line map. -/
noncomputable def linearPart (S : Set V) : Symmetry S →* (V →L[ℝ] V) where
  toFun g := (chart (g : V ≃ᵃ[ℝ] V)).1
  map_one' := by
    ext v
    have h := apply_eq_chart (1 : V ≃ᵃ[ℝ] V) v
    rw [chart_snd] at h
    have hone : (1 : V ≃ᵃ[ℝ] V) v = v :=
      congrFun AffineEquiv.coe_one v
    have hzero : (1 : V ≃ᵃ[ℝ] V) 0 = 0 :=
      congrFun AffineEquiv.coe_one 0
    rw [hone, hzero, add_zero] at h
    exact h.symm
  map_mul' g h := by
    simpa [ContinuousLinearMap.mul_def] using
      congrArg Prod.fst (chart_mul (g : V ≃ᵃ[ℝ] V) h)

theorem linearPart_continuous (S : Set V) (v : V) :
    Continuous fun g : Symmetry S => linearPart S g v := by
  have hchart : Continuous fun g : Symmetry S =>
      chart (g : V ≃ᵃ[ℝ] V) :=
    (symmetry_chart_embedding S).continuous
  have hlin : Continuous fun g : Symmetry S =>
      (chart (g : V ≃ᵃ[ℝ] V)).1 :=
    continuous_fst.comp hchart
  have hpair : Continuous fun A : V →L[ℝ] V => (A, v) :=
    continuous_id.prodMk continuous_const
  have happ : Continuous fun A : V →L[ℝ] V => A v := by
    change Continuous ((fun p : (V →L[ℝ] V) × V => p.1 p.2) ∘
      fun A => (A, v))
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V)
      (F := V)).continuous.comp hpair
  exact happ.comp hlin

end SymmetryAverage

/-- The reversible changes of a closed bounded state set with an interior form
a compact group. Averaging any dot product over that group leaves a dot
product that every linear part preserves. -/
theorem invariant_inner_of_symmetries
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hS : IsCompact S)
    (hInt : (interior S).Nonempty) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
        ∀ g : Symmetries.Symmetry S, ∀ u v,
          B (linearPart S g u) (linearPart S g v) = B u v := by
  exact @Averaging.exists_invariant_inner (Symmetries.Symmetry S) V _ _
    (Symmetries.symmetry_topologicalGroup hS hInt)
    (Symmetries.symmetry_compactSpace hS hInt) _ _
    (linearPart S) (linearPart_continuous S)

/-- Once the symmetries are rotations about a fixed center, pure states that
one symmetry can carry into each other lie at one distance from that center. -/
theorem sphere_from_rotations
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    {S : Set V} (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hS : ∀ g, ρ g '' S ⊆ S) {P : Set V}
    (hP : ∀ s ∈ P, ∀ t ∈ P, ∃ g, ρ g s = t) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V), c ∈ S ∧
      ∀ s ∈ P, ∀ t ∈ P,
        B (s - c) (s - c) = B (t - c) (t - c) := by
  obtain ⟨B, c, hcS, _, _, hc, hinv, _⟩ :=
    Averaging.rotations_about_a_center ρ hcont hne hcomp hconv hS
  exact ⟨B, c, hcS, Averaging.states_on_one_sphere ρ B hinv hc hP⟩

/-- A canonical pair forces a momentum floor. The horizon of a probe carrying
that momentum stays inside the region exactly when the region is at least the
length in `smallest_length`, with `ℏ` replaced by that floor. -/
theorem uncertain_probe_horizon
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (G hbar c dx : ℝ) (hG : 0 < G) (hh : hbar ≠ 0) (hc : 0 < c) (hx : 0 < dx)
    (hcomm : ∀ ψ : E, A (B ψ) - B (A ψ) =
      (Complex.I * (hbar : ℂ)) • ψ)
    (ψ : E) (hψ : ‖ψ‖ = 1) (hspread : Uncertainty.spread A ψ = dx) :
    |hbar| / (2 * dx) ≤ Uncertainty.spread B ψ ∧
      (2 * G / c ^ 4 * ((|hbar| / 2) * c / dx) ≤ dx ↔
        Real.sqrt (2 * (G * (|hbar| / 2) / c ^ 3)) ≤ dx) := by
  have hfloor := Uncertainty.canonical_pair A B hA hB hbar hcomm ψ hψ
  rw [hspread] at hfloor
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hmom : |hbar| / (2 * dx) ≤ Uncertainty.spread B ψ := by
    rw [div_le_iff₀ (mul_pos htwo hx)]
    have h2 := mul_le_mul_of_nonneg_right hfloor htwo.le
    have h3 : |hbar| ≤ dx * Uncertainty.spread B ψ * 2 := by
      simpa [div_mul_cancel₀ _ htwo.ne'] using h2
    have h4 : dx * Uncertainty.spread B ψ * 2 =
        Uncertainty.spread B ψ * (2 * dx) := by ring
    rw [h4] at h3
    exact h3
  have hbar' : 0 < |hbar| / 2 := div_pos (abs_pos.mpr hh) htwo
  exact ⟨hmom, Edge.smallest_length G (|hbar| / 2) c dx hG hbar' hc hx⟩

/-- Einstein's tensor of the smooth anti-de Sitter metric has zero divergence,
because that is true of every smooth metric. -/
theorem ads_einstein_conserved (d : ℕ) {L : ℝ} (hL : L ≠ 0)
    (i : Fin (d + 1)) :
    Curvature.divergence (Curvature.smoothD (d + 1))
      (Curvature.leviCivita (Curvature.smoothD (d + 1))
        (AntiDeSitter.ads d L) (AntiDeSitter.adsInv d L))
      (AntiDeSitter.adsInv d L)
      (Curvature.einstein (Curvature.smoothD (d + 1))
        (Curvature.leviCivita (Curvature.smoothD (d + 1))
          (AntiDeSitter.ads d L) (AntiDeSitter.adsInv d L))
        (AntiDeSitter.ads d L) (AntiDeSitter.adsInv d L)) i = 0 :=
  Curvature.smooth_einstein_tensor_conserved (AntiDeSitter.ads d L)
    (AntiDeSitter.adsInv d L)
    (AntiDeSitter.metric_symm _
      (AntiDeSitter.minkowski_symm _) L)
    (AntiDeSitter.smooth_inverse d hL) i

open AdSBoundary AdSSymmetry in
theorem cardy_from_boundary_stress (hL : 0 < L) (hG : 0 < G) (hq : |q| ≤ p)
    (c : ℝ) (stress : ∀ X T : Field, Chiral 1 X → Chiral 1 T →
      (L / (8 * G)) • coadjoint D X T = ward c X ((L / (4 * G)) • T)) :
    cardy c ((mass L G p q * L + spin L G p q) / 2) ((mass L G p q * L - spin L G p q) / 2)
      = entropy G p := by
  rw [(central_charge L G c).mp stress, rotating_cardy hL hG hq]

end FromAxioms.Connections
