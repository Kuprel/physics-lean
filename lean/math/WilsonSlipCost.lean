import math.WilsonSlipSize
import math.WilsonFatBox

/-!
# From independent noise to the next slice

The line of type a and level J from 0 to B^J e_c is compared with the line in the next slice, carried
back by the poles. If independent noise on the links has a cost of at most Δ in L^q, then the two lines
differ by at most 2Δ in L^q (`slip_cost`). The bound for the cost is in `WilsonSlip`.
-/

set_option autoImplicit false

namespace Theory.WilsonSlip
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonKnit Theory.WilsonNoise Theory.WilsonCocycle Theory.WilsonSmear Theory.WilsonFat
open Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius Theory.WilsonPairNoise
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The comparison with the next slice is the comparison by the poles. -/
theorem mismatch_next (a c : Axis) (m J : ℕ) (y : Cell → Uni N) :
    mismatch (others a) m J c y (next a y) = ‖(cord (others a) m J y 0 c : Matrix N N ℂ) -
      (pole a m J y 0 * cord (others a) m J y (unit a) c *
        (pole a m J y (wide m ^ J • unit c))⁻¹ : Uni N)‖ := by
  let h : (Axis → ℤ) → Uni N := fun v => y (v,a)
  have t (z : Axis → ℤ) : ties (others a) m y (next a y) (fun _ => 1) J z =
      pole a m J y (wide m ^ J • z) * (h (wide m ^ J • z))⁻¹ := by
    have r := ties_regauge (others a) m y (shift (unit a) y) h (fun _ => 1) h J z
    have p := ties_pole a m J y 0 z
    simp only [shift_zero,zero_add,add_zero] at p
    have r1 : regauge (fun _ => 1) y = y := by
      funext e
      rw [regauge_apply,one_mul,inv_one,mul_one]
    simp only [one_mul,mul_inv_cancel,r1] at r
    change ties (others a) m y (shift (unit a) y) h J z = _ at p
    rw [← p]
    exact r
  have k : knits (others a) m J (next a y) (0,c) = h 0 * cord (others a) m J y (unit a) c *
      (h (wide m ^ J • unit c))⁻¹ := by
    have r := congrFun (knits_regauge (others a) m (shift (unit a) y) h J) (0,c)
    rw [regauge_apply] at r
    simp only [smul_zero,zero_add] at r
    exact r
  have o : cord (others a) m J y 0 c = knits (others a) m J y (0,c) := by rw [cord,shift_zero]
  rw [mismatch,t,t,k,smul_zero,o]
  congr 3
  group

/-- The links of the box of a line. -/
theorem box_links {a c : Axis} (hc : c ≠ a) {m J : ℕ} {e : Cell}
    (he : e ∈ crate (low (others a) m J 0) (high (others a) m J (unit c))) : e.1 a = 0 ∧ e.2 ≠ a := by
  have w := mem_crate.mp he
  have ra (n : ℤ) : rad (others a) n a = 0 := ite_eq_right (by simp [others])
  have l0 : low (others a) m J 0 a = 0 := by simp [low,ra]
  have u1 : (unit c : Axis → ℤ) a = 0 := by simp [unit,hc.symm]
  have u0 : high (others a) m J (unit c) a = 0 := by simp [high,ra,u1]
  have l : (0:ℤ) ≤ e.1 a := l0.symm.le.trans (w.1 a)
  have u : e.1 a + (unit e.2 : Axis → ℤ) a ≤ 0 := (w.2 a).trans u0.le
  have n : (0:ℤ) ≤ (unit e.2 : Axis → ℤ) a := unit_nonneg e.2 a
  have z : (unit e.2 : Axis → ℤ) a = 0 := by omega
  refine ⟨by omega,fun h => ?_⟩
  rw [h] at z
  simp [unit] at z

theorem crowd_others (a : Axis) : crowd (others a) = 5^(Extra.D+2) * (Extra.D+2) := by
  have c : (others a).card = Extra.D+2 := by
    rw [others,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
    rfl
  rw [crowd,Theory.WilsonBump.brick_card,c]

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {γ : Measure (Uni N)} [IsProbabilityMeasure γ]
  {P : Measure (Cell → G)} [IsProbabilityMeasure P]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem dress_state {E : Finset Cell} :
    Continuous fun ω : (E → Uni N) × (Cell → G) => dress ω.1 (field R ω.2) :=
  dress_cont.comp (((field_cont R).comp continuous_snd).prodMk continuous_fst)

/-- The one-step inequality for the pairings of the links in the box of a line. -/
def Steps (R : Colour G N) (γ : Measure (Uni N)) (P : Measure (Cell → G)) (a : Axis) : Prop :=
  ∀ {E : Finset Cell}, (∀ e ∈ E, e.1 a = 0 ∧ e.2 ≠ a) →
    ∀ {F H : (Cell → Uni N) → (Cell → Uni N) → ℝ},
      Continuous F.uncurry → Continuous H.uncurry → Pairing E F → Pairing E H →
      (∀ u v, 0 ≤ F u v) → (∀ u v, 0 ≤ H u v) → (∀ u v w, F u v ≤ H w u + H w v) →
      ∫ x, F (field R x) (next a (field R x)) ∂P ≤
        2 * ∫ x, ∫ g : E → Uni N, H (dress g (field R x)) (field R x) ∂Measure.pi (fun _ => γ) ∂P

/-- The box of a line. -/
def box (a c : Axis) (m J : ℕ) : Finset Cell :=
  crate (low (others a) m J 0) (high (others a) m J (unit c))

omit [IsProbabilityMeasure P] in
omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace
  G] [IsProbabilityMeasure γ] in
theorem pair_step {a c : Axis} (hc : c ≠ a) {m J : ℕ} (q : ℕ) (step : Steps R γ P a) :
    ∫ x, mismatch (others a) m J c (field R x) (next a (field R x)) ^ q ∂P ≤
      2 * ∫ x, ∫ g : box a c m J → Uni N, 2^(q-1) *
        cost (others a) m J c (dress g (field R x)) (field R x) ^ q ∂Measure.pi (fun _ => γ) ∂P := by
  have same {u u' : Cell → Uni N} (h : ∀ e ∈ box a c m J, u e = u' e) :
      Same (low (others a) m J 0) (high (others a) m J (unit c)) u u' :=
    fun e he => h e (mem_crate.mpr he)
  refine step (E := box a c m J) (fun e he => box_links hc he)
    (F := fun u v => mismatch (others a) m J c u v ^ q)
    (H := fun w u => 2^(q-1) * cost (others a) m J c w u ^ q) ?_ ?_ ⟨fun h u v => ?_,?_⟩
      ⟨fun h u v => ?_,?_⟩ (fun u v => pow_nonneg (norm_nonneg _) _)
      (fun u v => mul_nonneg (by positivity) (pow_nonneg cost_nonneg _)) fun u v w => ?_
  · exact (mismatch_cont _ m continuous_fst continuous_snd J c).pow q
  · exact ((cost_cont _ m continuous_fst continuous_snd J c).pow q).const_mul _
  · simp only [mismatch_regauge]
  · intro u u' v v' hu hv
    simp only [mismatch_same (same hu) (same hv)]
  · simp only [WilsonCocycle.cost_regauge]
  · intro u u' v v' hu hv
    simp only [cost_same (same hu) (same hv)]
  · exact (pow_le_pow_left₀ (norm_nonneg _) mismatch_le q).trans
      ((add_pow_le cost_nonneg cost_nonneg q).trans_eq (mul_add _ _ _))

omit [IsTopologicalGroup G] [T2Space G] in
theorem pair_cost {a c : Axis} (hc : c ≠ a) {m J q : ℕ} (hq : 1 ≤ q) {Δ : ℝ} (step : Steps R γ P a)
    (small : Small (stage γ (box a c m J) P) q
      (fun ω => cost (others a) m J c (dress ω.1 (field R ω.2)) (field R ω.2)) Δ) :
    ∫ x, mismatch (others a) m J c (field R x) (next a (field R x)) ^ q ∂P ≤ (2*Δ)^q := by
  obtain ⟨Δ0,_,_,s⟩ := (Small.iff_integral hq).mp small
  have cS : Continuous fun ω : (box a c m J → Uni N) × (Cell → G) =>
      2^(q-1) * cost (others a) m J c (dress ω.1 (field R ω.2)) (field R ω.2) ^ q :=
    ((cost_cont _ m dress_state ((field_cont R).comp continuous_snd) J c).pow q).const_mul _
  have fub := integral_prod_symm _ (WilsonField.cont_int (stage γ (box a c m J) P) cS)
  have b : ∫ ω, 2^(q-1) * cost (others a) m J c (dress ω.1 (field R ω.2)) (field R ω.2) ^ q
      ∂stage γ (box a c m J) P ≤ 2^(q-1) * Δ^q := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((le_of_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun ω => ?_))).trans s) (by positivity)
    simp only [Real.norm_of_nonneg cost_nonneg]
  refine (pair_step hc q step).trans ?_
  refine (mul_le_mul_of_nonneg_left (fub.symm.le.trans b) zero_le_two).trans_eq ?_
  obtain ⟨n,rfl⟩ : ∃ n, q = n+1 := ⟨q-1,by omega⟩
  rw [Nat.add_sub_cancel,mul_pow,pow_succ 2 n]
  ring

/-- The difference of a line and the line in the next slice. -/
def hitch (R : Colour G N) (a c : Axis) (m J : ℕ) (x : Cell → G) : Matrix N N ℂ :=
  (cord (others a) m J (field R x) 0 c : Matrix N N ℂ) -
    (pole a m J (field R x) 0 * cord (others a) m J (field R x) (unit a) c *
      (pole a m J (field R x) (wide m ^ J • unit c))⁻¹ : Uni N)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem hitch_cont (a c : Axis) (m J : ℕ) : Continuous (hitch R a c m J) :=
  ((continuous_subtypeVal.comp (cord_cont _ c m J 0)).sub (continuous_subtypeVal.comp
    (((pole_cont a m J 0).mul (cord_cont _ c m J _)).mul (pole_cont a m J _).inv))).comp (field_cont R)

omit [IsTopologicalGroup G] [T2Space G] in
/-- From the cost of independent noise to the comparison with the next slice. -/
theorem slip_cost {a c : Axis} (hc : c ≠ a) {m J q : ℕ} (hq : 1 ≤ q) {Δ : ℝ} (step : Steps R γ P a)
    (small : Small (stage γ (box a c m J) P) q
      (fun ω => cost (others a) m J c (dress ω.1 (field R ω.2)) (field R ω.2)) Δ) :
    Small P q (hitch R a c m J) (2*Δ) := by
  refine (Small.iff_integral hq).mpr ⟨mul_nonneg zero_le_two small.nonneg,
    (WilsonField.cont_int P (hitch_cont a c m J)).aestronglyMeasurable,
    WilsonField.cont_int P ((hitch_cont a c m J).norm.pow q),?_⟩
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
    (pair_cost hc hq step small)
  simp only [mismatch_next,hitch]

end

end
end Theory.WilsonSlip
