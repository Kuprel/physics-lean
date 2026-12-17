import ChallengeSpec
import FromAxioms.WilsonClustering
import FromAxioms.WilsonSpectrum

/-!
# Checks against the public Wilson challenge

Checked against https://github.com/yang-mills-group/OpenAI-YM-20261028
Revision 3456e5e75cf8d4cd558955a5c7638fba2d68f464.

The proofs use the three public interface files and apply to every matching
reconstruction. The upstream construction proof is independent of this check.
The lattice estimate is for bounded continuous real observables and counts
separation along axis zero. The spectral test uses the public time coordinate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open FromAxioms MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

def spectrum (T : Hierarchy C) : WilsonSpectrum.Resolution Spacetime T.H.carrier where
  energy := time
  measurable := by unfold time; fun_prop
  proj := T.theory.energyMomentum.projection
  mul := T.theory.energyMomentum.intersection
  adj := T.theory.energyMomentum.selfAdjoint
  diag := T.theory.energyMomentum.diagonal
  eval := T.theory.energyMomentum.diagonalIdentity

/-- A common low-energy constant on just one ball of approximable field
vectors is equivalent to a gap in the selected phase. -/
theorem test (T : Hierarchy C) (h : T.Reconstructed) :
    (∃ d : ℝ, 0 < d ∧ T.theory.energyMomentum.projection (time ⁻¹' Ioc 0 d) = 0) ↔
    ∃ M : ℝ, 0 ≤ M ∧ (interior (closure ((T.theory.fields.domain : Set T.H.carrier) ∩
      {x | ∀ u ∈ Ioc (0:ℝ) 1,
        (T.theory.energyMomentum.diagonal x).real (time ⁻¹' Ioc 0 u) ≤ M * u^2}))).Nonempty :=
  (spectrum T).dense_criterion h.axioms.w1.domain.denseDomain

theorem alternative (T : Hierarchy C) (h : ¬ (spectrum T).Gap) :
    ∃ y : T.H.carrier, T.theory.energyMomentum.projection (time ⁻¹' Ioc 0 1) y = y ∧
      ∀ M ε : ℝ, 0 < ε → ∃ u ∈ Ioc (0:ℝ) 1, u < ε ∧ M*u^2 <
        (T.theory.energyMomentum.diagonal y).real (time ⁻¹' Ioc 0 u) :=
  (spectrum T).obstruction h

theorem running (h : WilsonRegularity C) :
    WilsonLocal.Running (fun n => (C.denominator n).val) C.beta := by
  simpa only [WilsonLocal.Running,WilsonFamily.mesh,inv_inv] using h.running

theorem scaling (h : WilsonRegularity C) (p : ℕ → ℕ) :
    (∀ᶠ n : ℕ in atTop, ∀ k, 1/1152 < C.beta n k) ∧
    Tendsto (fun n => -((C.denominator n).val : ℝ) * Real.log
      (1 - Real.exp (-2 * C.beta n (p n) *
        (3 * ((C.period (p n)).val * (C.denominator n).val)^3 : ℕ)))) atTop (𝓝 0) :=
  (running h).limit C.denominatorStrict (fun k => (C.period k).val) p (fun k => (C.period k).pos)

theorem cone_zero {p : Spacetime} (hc : p ∈ forwardCone) (ht : time p ≤ 0) : p = 0 := by
  have b : ‖spatial p‖ ≤ time p := hc
  have s : spatial p = 0 := norm_le_zero_iff.mp (b.trans ht)
  have t : time p = 0 := le_antisymm ht ((norm_nonneg _).trans b)
  apply PiLp.ext
  intro i
  induction i using Fin.lastCases with
  | last => exact t
  | cast j => exact congrArg (fun v : YangMills.Space => v j) s

/-- The spectral complement of positive energies acts only on the vacuum.
This concerns arbitrary states of the selected theory. -/
theorem vacuum_only (T : Hierarchy C) (h : T.Reconstructed) (v : T.H.carrier)
    (zero : (T.theory.energyMomentum.diagonal v) (time ⁻¹' Ioi 0) = 0) :
    ∃ c : ℂ, c • T.theory.fields.vacuum.val = v := by
  let P := T.theory.energyMomentum
  let μ := P.diagonal v
  have c : IsClosed forwardCone := by
    apply isClosed_le
    · apply Continuous.norm
      unfold spatial
      fun_prop
    unfold time
    fun_prop
  have s : ∀ᵐ p ∂μ, p ∈ forwardCone := by
    rw [ae_iff]
    change μ (forwardConeᶜ) = 0
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    change (↑((P.diagonal v).real forwardConeᶜ) : ℂ) = 0
    rw [P.diagonalIdentity c.measurableSet.compl]
    rw [show P.projection forwardConeᶜ = 0 from h.axioms.w0.positiveEnergy,zero_apply,inner_zero_right]
  have q : ∀ᵐ p ∂μ, time p ≤ 0 := by
    rw [ae_iff]
    simp only [not_le]
    exact zero
  have a : ∀ᵐ p ∂μ, p = 0 := by
    filter_upwards [s,q] with p hp zp
    exact cone_zero hp zp
  apply h.axioms.w0.uniqueVacuum
  intro t
  have e : charFun μ t = charFun μ 0 := by
    unfold charFun
    apply integral_congr_ae
    filter_upwards [a] with p hp
    simp [hp]
  let U := T.theory.translations
  have m : ⟪v,U.operator t v⟫_ℂ = ⟪v,v⟫_ℂ := by
    have e' := (h.axioms.w0.spectralRepresentation v t).symm.trans
      (e.trans (h.axioms.w0.spectralRepresentation v 0))
    rw [T.theory.translations.identity,ContinuousLinearMap.id_apply] at e'
    exact e'
  have b : ‖v - U.operator t v‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),m,U.unitary,inner_self_eq_norm_sq_to_K]
    change ‖v‖^2 - 2 * ((‖v‖ : ℂ)^2).re + ‖v‖^2 = 0
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp b))).symm

theorem positive_weight (T : Hierarchy C) (h : T.Reconstructed) (v : T.H.carrier)
    (hv : v ≠ 0) (ho : ⟪T.theory.fields.vacuum.val,v⟫_ℂ = 0) :
    0 < (T.theory.energyMomentum.diagonal v) (time ⁻¹' Ioi 0) := by
  by_contra! a
  obtain ⟨c,hc⟩ := vacuum_only T h v (nonpos_iff_eq_zero.mp a)
  rw [← hc,inner_smul_right,inner_self_eq_norm_sq_to_K,h.axioms.w1.domain.normalizedVacuum] at ho
  simp at ho
  rw [ho,zero_smul] at hc
  exact hv hc.symm

def energyLaw (T : Hierarchy C) (v : T.H.carrier) : Measure ℝ :=
  (T.theory.energyMomentum.diagonal v).map time

theorem positive_energy (T : Hierarchy C) (h : T.Reconstructed) (v : T.H.carrier)
    (hv : v ≠ 0) (ho : ⟪T.theory.fields.vacuum.val,v⟫_ℂ = 0) :
    ∃ E : ℝ, 0 < E ∧ E ∈ (energyLaw T v).support := by
  have a : 0 < energyLaw T v (Ioi 0) := by
    rw [energyLaw,Measure.map_apply (show Measurable time by unfold time; fun_prop) measurableSet_Ioi]
    exact positive_weight T h v hv ho
  exact Measure.nonempty_inter_support_of_pos a

theorem mass_criterion (T : Hierarchy C) :
    (∃ d : ℝ, 0 < d ∧ ∀ (v : T.H.carrier) E, E ∈ Ioo 0 d → E ∉ (energyLaw T v).support) ↔
      ¬ IsMeagre {v : T.H.carrier | ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioc (0:ℝ) 1,
        (T.theory.energyMomentum.diagonal v).real (time ⁻¹' Ioc 0 u) ≤ M*u^2} := by
  let P := spectrum T
  have eq (v : T.H.carrier) (u : ℝ) : energyLaw T v (Ioc 0 u) = 0 ↔ P.cut u v = 0 := by
    rw [energyLaw,Measure.map_apply (show Measurable time by unfold time; fun_prop) measurableSet_Ioc,
      ← measureReal_eq_zero_iff (by finiteness)]
    change (P.diag v).real (P.low u) = 0 ↔ _
    rw [P.diagonal,sq_eq_zero_iff,norm_eq_zero]
  change _ ↔ ¬ IsMeagre P.controlled
  rw [← P.criterion]
  constructor
  · rintro ⟨d,hd,b⟩
    refine ⟨d/2,by positivity,?_⟩
    ext v
    apply (eq v _).mp
    by_contra k
    obtain ⟨E,a,m⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr k)
    exact b v E ⟨a.1,a.2.trans_lt (by linarith only [hd])⟩ m
  rintro ⟨d,hd,k⟩
  refine ⟨d,hd,fun v E a h => ?_⟩
  have z := (eq v d).mpr (by rw [k]; rfl)
  have p := (Measure.mem_support_iff_forall E).mp h _ (Ioo_mem_nhds a.1 a.2)
  exact p.not_ge ((measure_mono Ioo_subset_Ioc_self).trans_eq z)

/-- A gapless phase would have unit vectors at arbitrarily low energy
whose overlaps are simultaneously small against every state satisfying
the quadratic estimate, at the rate given by that state's own constant. -/
theorem low_vectors (T : Hierarchy C) (h : ¬ (spectrum T).Gap)
    (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
    ∃ v : T.H.carrier, ‖v‖ = 1 ∧ (spectrum T).cut u v = v ∧
      ∀ (M : ℝ) (x : T.H.carrier), x ∈ (spectrum T).level M → ‖⟪v,x⟫_ℂ‖^2 ≤ M * u^2 := by
  let P := spectrum T
  have e : ∃ z, P.cut u z ≠ 0 := by
    by_contra! a
    exact h ⟨u,hu.1,ContinuousLinearMap.ext a⟩
  obtain ⟨z,hz⟩ := e
  let v := (‖P.cut u z‖⁻¹ : ℂ) • P.cut u z
  have n : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have q : P.cut u v = v := by
    unfold v
    rw [map_smul,P.nested le_rfl]
  refine ⟨v,n,q,fun M x hx => ?_⟩
  have a := (P.cut u).adjoint_inner_left x v
  rw [show (P.cut u).adjoint = P.cut u from P.adj (P.measurable_low u),q] at a
  have b := norm_inner_le_norm (𝕜 := ℂ) v (P.cut u x)
  rw [← a,n,one_mul] at b
  have c := hx u hu
  rw [P.diagonal] at c
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans c

/-- Fixed accuracy suffices. No rate of convergence to individual vectors
in the field domain is required. -/
theorem overlap_gap (T : Hierarchy C) (M c : ℝ) (hc : 0 < c)
    (detect : ∀ v : T.H.carrier, ‖v‖ = 1 → (spectrum T).cut 1 v = v →
      ∃ x : T.theory.fields.domain, x.val ∈ (spectrum T).level M ∧ c ≤ ‖⟪v,x.val⟫_ℂ‖^2) :
    (spectrum T).Gap := by
  by_contra a
  let u := min 1 (c / (|M| + 1))
  have p : 0 < u := by unfold u; positivity
  have b : u ≤ 1 := min_le_left _ _
  obtain ⟨v,hv,hv',k⟩ := low_vectors T a u ⟨p,b⟩
  have e : (spectrum T).cut 1 v = v := by
    let P := spectrum T
    have l : P.low u ⊆ P.low 1 := fun _ t => ⟨t.1,t.2.trans b⟩
    have w : (P.cut 1).comp (P.cut u) = P.cut u := by
      unfold WilsonSpectrum.Resolution.cut
      rw [P.mul (P.measurable_low 1) (P.measurable_low u),inter_eq_self_of_subset_right l]
    have j := DFunLike.congr_fun w v
    rw [ContinuousLinearMap.comp_apply,show P.cut u v = v from hv'] at j
    exact j
  obtain ⟨x,hx,d⟩ := detect v hv e
  have t := d.trans (k M x.val hx)
  have r : u * (|M|+1) ≤ c := (le_div_iff₀ (by positivity : 0 < |M|+1)).mp (min_le_right _ _)
  have w := mul_le_mul_of_nonneg_left (pow_le_of_le_one p.le b (by decide : (2:ℕ) ≠ 0))
    (abs_nonneg M)
  linarith only [t,r,p,w,mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg u)]

open Matrix TopologicalSpace
open scoped Matrix.Norms.Frobenius

def colour (g : GaugeGroup) : WilsonTransfer.Colour g.image (Fin (g.n+1)) where
  ρ := { toFun := fun x => x.val.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  cont := continuous_subtype_val.comp continuous_subtype_val
  unitary x := Matrix.UnitaryGroup.inv_val x.val

theorem compact (g : GaugeGroup) : CompactSpace g.image := by
  let n := Fin (g.n+1)
  let r := (Fintype.card n : ℝ) ^ (1/2 : ℝ)
  have c : IsCompact (unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
    apply (isCompact_closedBall (0 : Matrix n n ℂ) r).of_isClosed_subset isClosed_unitary
    intro A h
    have k := Matrix.mem_unitaryGroup_iff.mp h
    have w (i : n) : ∑ j, ‖A i j‖^2 = 1 := by
      have b := congrArg (fun M => (M i i).re) k
      simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Complex.re_sum,Complex.mul_conj,
        ← Complex.ofReal_pow,Complex.normSq_eq_norm_sq] using b
    rw [Metric.mem_closedBall,dist_zero_right,Matrix.frobenius_norm_def]
    have eq : ∑ i, ∑ j, ‖A i j‖^(2 : ℝ) = (Fintype.card n : ℝ) := by
      simp only [Real.rpow_two,w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact le_of_eq (congrArg (fun x : ℝ => x ^ (1/2 : ℝ)) eq)
  have : CompactSpace (UnitaryRepresentation g.n) := isCompact_iff_compactSpace.mp c
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

theorem countable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    secondCountableTopology_induced _ (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)
      (fun x : UnitaryRepresentation g.n => x.val)
  exact secondCountableTopology_induced _ (UnitaryRepresentation g.n) (fun x : g.image => x.val)

theorem same_law (g : GaugeGroup) (l : ℕ+) (β : ℝ) (ν : Measure g.image) :
    WilsonLocal.law (colour g) ν l.val β = wilsonLaw g l β ν := by
  have e (x : Configuration g l) :
      (WilsonLocal.grid (WilsonLocal.side l.val)).density (colour g) β x =
        Real.exp (-β * wilsonEnergy x) := by
    simp only [WilsonLocal.Sides.density,WilsonTransfer.Colour.trace,Fintype.card_fin]
    rfl
  unfold WilsonLocal.law wilsonLaw
  simp only [e]

open TopologicalSpace
open WilsonLocal (layer Apart)

theorem cluster (l : ℕ+) (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)
    (F f : C(Configuration g l,ℝ)) {M B : ℝ} (hm : 0 ≤ M) (hB : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ M) (hf : ∀ x, |f x| ≤ B)
    (left : ∀ i, layer i ≠ 0 → ∀ x y, Apart i x y → F x = F y)
    (s : Finset (Site l × Axis)) (right : ∀ i ∉ s, ∀ x y, Apart i x y → f x = f y)
    (r : ℕ) (far : ∀ i ∈ s, r ≤ layer i) :
    |(∫ x, F x * f x ∂wilsonLaw g l β ν) -
      (∫ x, F x ∂wilsonLaw g l β ν) * (∫ x, f x ∂wilsonLaw g l β ν)| ≤
      8 * M * B * s.card * (1/2 : ℝ)^r := by
  have := compact g
  have := countable g
  rw [← same_law]
  exact WilsonLocal.clustering (colour g) ν (L := l.val) hb hs F f hm hB hF hf left s right r far

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.overlap_gap
#print axioms WilsonPublicCheck.positive_energy
#print axioms WilsonPublicCheck.mass_criterion
#print axioms WilsonPublicCheck.cluster
#print axioms WilsonPublicCheck.test
#print axioms WilsonPublicCheck.alternative
#print axioms WilsonPublicCheck.scaling
