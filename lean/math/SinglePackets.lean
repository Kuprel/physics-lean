import math.SymmetricEnergy

/-!
# One-particle packets testing the energy of a continuous mode
-/
namespace Theory.SymmetricPackets
noncomputable section
open MeasureTheory Set Filter Topology SchrodingerMath
open scoped ENNReal InnerProductSpace

variable {X : Type*} {S : Set X}

def single (S : Set X) := {z : Configuration X | ∃ x ∈ S, z.labels = {x}}

theorem one_iff (x : Fin 1 → X) :
    pack 1 x ∈ single S ↔ x 0 ∈ S := by
  simp [single,pack_sum]

theorem only_one {n} {x : Fin n → X} (h : pack n x ∈ single S) : n = 1 := by
  obtain ⟨a,_,e⟩ := h
  rw [← particles _ x,number,e,Multiset.card_singleton]

theorem other {n} (hn : n ≠ 1) : (pack n) ⁻¹' single S = ∅ := by
  ext x
  exact iff_false_intro fun h => hn (only_one h)

variable [MeasurableSpace X]

theorem measurable_single (hs : MeasurableSet S) : MeasurableSet (single S) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((pack n) ⁻¹' single S)
  by_cases hn : n = 1
  · subst n
    have k : pack 1 ⁻¹' single S = (fun x : Fin 1 → X => x 0) ⁻¹' S :=
      Set.ext fun _ => one_iff _
    rw [k]
    exact measurable_pi_apply 0 hs
  rw [other hn]
  exact MeasurableSet.empty

variable (μ : Measure X) [SigmaFinite μ]

theorem measure_single (hs : MeasurableSet S) : space μ (single S) = μ S := by
  rw [space,Measure.sum_apply _ (measurable_single hs),tsum_eq_single 1]
  · rw [Measure.map_apply (measurable_pack _) (measurable_single hs)]
    have h : pack 1 ⁻¹' single S = univ.pi (fun _ : Fin 1 => S) := by
      ext x
      simp [one_iff,Set.mem_pi]
    rw [h,sector,Measure.pi_pi,Fintype.prod_unique]
  intro n hn
  rw [Measure.map_apply (measurable_pack _) (measurable_single hs),other hn,measure_empty]

variable {e : X → ℝ} (he : Measurable e)

/-- Approximate eigenvectors in a specified one-particle band, with
no assumption of normalizable exact momentum eigenvectors. -/
theorem packet (hs : MeasurableSet S) (hp : 0 < μ S) (hf : μ S < ∞)
    {E d : ℝ} (hd : 0 < d) (h : ∀ x ∈ S, |e x - E| ≤ d) :
    ∃ u : (hamiltonian μ he).domain, 0 < ‖u.val‖ ∧
      (∀ᵐ z ∂space μ, u.val z ≠ 0 → z ∈ single S) ∧
      ‖hamiltonian μ he u - (E:ℂ) • u.val‖ ≤ d * ‖u.val‖ := by
  have hfin := (measure_single μ hs).trans_lt hf
  let u : Fock μ := indicatorConstLp 2 (measurable_single hs) hfin.ne (1 : ℂ)
  have read : ⇑u =ᵐ[space μ] (single S).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  have loc : ∀ᵐ z ∂space μ, u z ≠ 0 → z ∈ single S := by
    filter_upwards [read] with z hz hn
    exact by_contra fun h' => hn (hz.trans (indicator_of_notMem h' _))
  have band (z) (hz : z ∈ single S) : |total e z - E| ≤ d := by
    obtain ⟨a,ha,e'⟩ := hz
    simpa [total,e'] using h a ha
  have dom : u ∈ (hamiltonian μ he).domain := by
    refine (Multiplier.domain (LinearIsometryEquiv.refl ℂ (Fock μ))
      (measurable_total he) u).mpr ?_
    change MemLp (fun z => (total e z : ℂ)*u z) 2 (space μ)
    refine ((Lp.memLp u).norm.const_smul (d + |E|)).mono'
      ((Complex.continuous_ofReal.measurable.comp (measurable_total he)).mul
        (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable ?_
    filter_upwards [loc] with z hz
    by_cases l : u z = 0
    · simp [l]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp
      ((abs_sub_abs_le_abs_sub (total e z) E).trans (band z (hz l)))) (norm_nonneg _)
  let v : (hamiltonian μ he).domain := ⟨u,dom⟩
  refine ⟨v,?_,loc,?_⟩
  · change 0 < ‖u‖
    unfold u
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,
      measureReal_def,measure_single μ hs]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hf.ne) _
  rw [← norm_smul_of_nonneg hd.le]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [value μ he v,loc,Lp.coeFn_sub (hamiltonian μ he v) ((E:ℂ) • v.val),
    Lp.coeFn_smul (E:ℂ) v.val,Lp.coeFn_smul d v.val] with z he' hz ht hs' hd'
  rw [ht,Pi.sub_apply,hs',Pi.smul_apply,smul_eq_mul,he',← sub_mul,← Complex.ofReal_sub,
    hd',Pi.smul_apply,norm_smul_of_nonneg hd.le,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases l : v.val z = 0
  · simp [l]
  exact mul_le_mul_of_nonneg_right (band z (hz l)) (norm_nonneg _)

end
end Theory.SymmetricPackets
