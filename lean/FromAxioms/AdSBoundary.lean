import FromAxioms.AdSGravity

/-!
# Reconstruction in three-dimensional Einstein gravity

In the gauge of `AdSGravity`, smooth vacuum solutions with flat conformal boundary
are in bijection with two smooth functions of one real variable. They are recovered
as the two null components of the boundary stress, in geometric units.

Work on the angular cover. No periodicity, quotient, quantum state counting, or
equality of quantum theories is assumed or concluded here.

For the usual solution in outgoing coordinates see Barnich and Troessaert,
arXiv:1309.0794, §3.1. We use an ingoing radial cross term.
-/

namespace FromAxioms.AdSBoundary

open FromAxioms.Curvature FromAxioms.AdSGravity
open FromAxioms.BTZ (radius reciprocal)
open Filter Topology Real
open scoped ContDiff

noncomputable section

abbrev Field := ↥(SmoothFn 3)
abbrev Point := Fin 3 → ℝ
abbrev D := smoothD 3

def value (f : Field) (p : Point) := (f : Point → ℝ) p

theorem chart : Chart radius reciprocal D := by
  have H := BTZ.smooth_chart 1 0 0
  exact ⟨H.unit, H.radius, H.reciprocal, smoothD_commuting 3⟩

theorem field_ext {f g : Field} (h : ∀ t q x, value f ![t, q, x] = value g ![t, q, x]) :
    f = g := by
  apply Subtype.ext
  funext p
  have hp : ![p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
  simpa only [hp, value] using h (p 0) (p 1) (p 2)

theorem value_two (f : Field) (p : Point) : value (2 * f) p = 2 * value f p := by
  rw [two_mul, two_mul]
  rfl

theorem radial_constant {f : Field} (hf : D 1 f = 0) (t x q s : ℝ) :
    value f ![t, q, x] = value f ![t, s, x] := by
  have h : ∀ a : ℝ, HasDerivAt (fun z : ℝ => value f ![t, z, x]) 0 a := by
    intro a
    have hl : HasDerivAt (fun z : ℝ => ![t, z, x]) (Pi.single 1 (1 : ℝ)) a := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i <;> simp
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_id' _
      · exact hasDerivAt_const _ _
    have hd := ((smooth_differentiable f ![t, a, x]).hasFDerivAt.comp_hasDerivAt a hl)
    change HasDerivAt (fun z : ℝ => value f ![t, z, x]) (value (D 1 f) ![t, a, x]) a at hd
    rw [hf] at hd
    exact hd
  exact is_const_of_deriv_eq_zero (fun a => (h a).differentiableAt) (fun a => (h a).deriv) q s

/-- Vanishing of the order r² part as q = log r tends to infinity at each boundary point. -/
def Subleading (f : Field) : Prop :=
  ∀ t x : ℝ, Tendsto (fun q : ℝ => exp (-q) ^ 2 * value f ![t, q, x]) atTop (𝓝 0)

theorem decay : Tendsto (fun q : ℝ => exp (-q) ^ 2) atTop (𝓝 0) := by
  simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).pow 2

theorem subleading_of_constant {f : Field} (hf : D 1 f = 0) : Subleading f := by
  intro t x
  simp_rw [fun q => radial_constant hf t x q 0]
  simpa using decay.mul_const (value f ![t, 0, x])

/-- The growth condition eliminates the second radial solution. Both constants
of integration are obtained directly from the differential equation. -/
theorem exclude_growing {f : Field} (h : D 1 (D 1 f) = 2 * D 1 f) (hf : Subleading f) :
    D 1 f = 0 := by
  have hA : D 1 (2 * f - D 1 f) = 0 := by
    simp [Derivation.leibniz, deriv_two, h]
  have hB : D 1 (reciprocal ^ 2 * D 1 f) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, chart.reciprocal, h]
    ring
  apply field_ext
  intro t q x
  let a := value (2 * f - D 1 f) ![t, q, x]
  let b := exp (-q) ^ 2 * value (D 1 f) ![t, q, x]
  have hid (s : ℝ) :
      2 * (exp (-s) ^ 2 * value f ![t, s, x]) - exp (-s) ^ 2 * a = b := by
    have ha : 2 * value f ![t, s, x] - value (D 1 f) ![t, s, x] = a := by
      rw [← value_two]
      exact radial_constant hA t x s q
    have hb : exp (-s) ^ 2 * value (D 1 f) ![t, s, x] = b := by
      simpa [value, b, reciprocal, AntiDeSitter.expCoord] using radial_constant hB t x s q
    linear_combination exp (-s) ^ 2 * ha + hb
  have ht := ((hf t x).const_mul 2).sub (decay.mul_const a)
  simp only [hid, mul_zero, zero_mul, sub_zero] at ht
  have hb : b = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  exact (mul_eq_zero.mp hb).resolve_left (by positivity)

/-- Both components subleading in the geometry with the leading flat metric removed. -/
def Solution (L : ℝ) (P Q : Field) : Prop :=
  Vacuum radius reciprocal P Q D L ∧ Subleading P ∧ Subleading Q

theorem field_equations {L : ℝ} (hL : L ≠ 0) (P Q : Field) :
    Solution L P Q ↔ D 1 P = 0 ∧ D 1 Q = 0 ∧ Conserved P Q D := by
  constructor
  · rintro ⟨h, _, hb⟩
    have hQ := exclude_growing (radial_ode _ _ _ _ _ _ chart hL h) hb
    have hP := radial_P_zero _ _ _ _ _ _ chart hL h hQ
    exact ⟨hP, hQ, (vacuum_iff_conserved _ _ _ _ _ _ chart hL hP hQ).mp h⟩
  · rintro ⟨hp, hq, hc⟩
    exact ⟨(vacuum_iff_conserved _ _ _ _ _ _ chart hL hp hq).mpr hc,
      subleading_of_constant hp, subleading_of_constant hq⟩

/-! ## The two characteristics -/

/-- A boundary profile has just one argument. -/
abbrev Profile := {f : ℝ → ℝ // ContDiff ℝ ∞ f}

def restrict (f : Field) : Profile :=
  ⟨fun s => value f ![s, 0, 0], (smooth_contDiff f).comp (f := fun s : ℝ => ![s, 0, 0]) (by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp <;> fun_prop)⟩

def extend (a : ℝ) (F : Profile) : Field :=
  ⟨fun p => F.val (p 0 + a * p 2), F.property.comp
    (f := fun p : Point => p 0 + a * p 2) (by fun_prop)⟩

theorem restrict_extend (a : ℝ) (F : Profile) : restrict (extend a F) = F := by
  apply Subtype.ext
  funext t
  change F.val (t + a * 0) = F.val t
  simp

def Chiral (a : ℝ) (f : Field) : Prop := D 1 f = 0 ∧ D 2 f = a • D 0 f

theorem extend_chiral (a : ℝ) (F : Profile) : Chiral a (extend a F) := by
  have hd (p : Point) := (hasFDerivAt_apply 0 p (𝕜 := ℝ)).add
    ((hasFDerivAt_apply 2 p (𝕜 := ℝ)).const_mul a)
  have he (p : Point) := ((F.property.differentiable (by simp)
    (p 0 + a * p 2)).hasDerivAt.comp_hasFDerivAt p (hd p)).fderiv
  change ∀ p : Point, fderiv ℝ (extend a F : Point → ℝ) p = _ at he
  constructor <;> apply Subtype.ext <;> funext p <;>
    simp only [D, Subalgebra.coe_smul, Pi.smul_apply, smoothD_apply] <;>
    simp [he, mul_comm]

theorem along_characteristic {a : ℝ} {f : Field} (hf : Chiral a f) (t q x : ℝ) :
    value f ![t, q, x] = value f ![t + a * x, 0, 0] := by
  let γ : ℝ → Point := fun s => ![t + a * (x - s), q, s]
  have hγ (s : ℝ) : HasDerivAt γ (Pi.single 2 1 - a • Pi.single 0 1) s := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp [γ]
    · simpa using (((hasDerivAt_id' s).const_sub x).const_mul a).const_add t
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
  have h (s : ℝ) : HasDerivAt (fun z => value f (γ z)) 0 s := by
    have hd := (smooth_differentiable f (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    rw [map_sub, map_smul] at hd
    change HasDerivAt (fun z => value f (γ z))
      (value (D 2 f) (γ s) - a • value (D 0 f) (γ s)) s at hd
    rw [hf.2, show value (a • D 0 f) (γ s) = a • value (D 0 f) (γ s) by rfl, sub_self] at hd
    exact hd
  have he := is_const_of_deriv_eq_zero (fun a => (h a).differentiableAt)
    (fun a => (h a).deriv) x 0
  simp [γ] at he
  exact he.trans (radial_constant hf.1 _ _ _ _)

theorem extend_restrict {a : ℝ} {f : Field} (hf : Chiral a f) :
    extend a (restrict f) = f := by
  apply field_ext
  intro t q x
  exact (along_characteristic hf t q x).symm

/-- Form the two chiral components of the traceless tensor once. -/
theorem chiral_pair (P Q : Field) :
    (D 1 P = 0 ∧ D 1 Q = 0 ∧ Conserved P Q D) ↔
      Chiral 1 (P + Q) ∧ Chiral (-1) (P - Q) := by
  simp only [Chiral, Conserved, map_add, map_sub, one_smul, neg_one_smul]
  constructor
  · rintro ⟨hp, hq, ht, hx⟩
    simp [hp, hq, ht, hx, add_comm, neg_sub]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (two_unit (A := Field)).mul_right_eq_zero.mp
      linear_combination h1 + h3
    · apply (two_unit (A := Field)).mul_right_eq_zero.mp
      linear_combination h1 - h3
    · apply sub_eq_zero.mp
      apply (two_unit (A := Field)).mul_right_eq_zero.mp
      linear_combination -h2 + h4
    · apply sub_eq_zero.mp
      apply (two_unit (A := Field)).mul_right_eq_zero.mp
      linear_combination -h2 - h4

def reconstruct (F : Profile × Profile) : Field × Field :=
  let l := extend 1 F.1
  let r := extend (-1) F.2
  ((1 / 2 : ℝ) • (l + r), (1 / 2 : ℝ) • (l - r))

theorem reconstruct_plus (F : Profile × Profile) :
    (reconstruct F).1 + (reconstruct F).2 = extend 1 F.1 := by
  simp only [reconstruct]
  module

theorem reconstruct_minus (F : Profile × Profile) :
    (reconstruct F).1 - (reconstruct F).2 = extend (-1) F.2 := by
  simp only [reconstruct]
  module

theorem solution_reconstruct {L : ℝ} (hL : L ≠ 0) (F : Profile × Profile) :
    Solution L (reconstruct F).1 (reconstruct F).2 := by
  rw [field_equations hL, chiral_pair, reconstruct_plus, reconstruct_minus]
  exact ⟨extend_chiral _ _, extend_chiral _ _⟩

abbrev Solutions (L : ℝ) := {f : Field × Field // Solution L f.1 f.2}

def readout (f : Field × Field) : Profile × Profile :=
  (restrict (f.1 + f.2), restrict (f.1 - f.2))

theorem readout_reconstruct (F : Profile × Profile) : readout (reconstruct F) = F := by
  simp [readout, reconstruct_plus, reconstruct_minus, restrict_extend]

theorem reconstruct_readout {L : ℝ} (hL : L ≠ 0) (s : Solutions L) :
    reconstruct (readout s.val) = s.val := by
  have h := s.property
  rw [field_equations hL, chiral_pair] at h
  apply Prod.ext <;>
    simp only [reconstruct, readout, extend_restrict h.1, extend_restrict h.2] <;> module

/-- Classical reconstruction with both inverse laws, for the full smooth solution
space of the gauge-fixed problem. -/
def correspondence {L : ℝ} (hL : L ≠ 0) : Solutions L ≃ Profile × Profile where
  toFun s := readout s.val
  invFun F := ⟨reconstruct F, solution_reconstruct hL F⟩
  left_inv s := Subtype.ext (reconstruct_readout hL s)
  right_inv := readout_reconstruct

/-- The two profiles suffice to predict every subleading coefficient, at every point. -/
theorem solution_values {L : ℝ} (hL : L ≠ 0) (s : Solutions L) (t q x : ℝ) :
    value (s.val.1 + s.val.2) ![t, q, x] = ((correspondence hL s).1).val (t + x) ∧
    value (s.val.1 - s.val.2) ![t, q, x] = ((correspondence hL s).2).val (t - x) := by
  have h := s.property
  rw [field_equations hL, chiral_pair] at h
  constructor
  · simpa only [one_mul] using! along_characteristic h.1 t q x
  · simpa only [neg_one_mul, sub_eq_add_neg] using! along_characteristic h.2 t q x


end

end FromAxioms.AdSBoundary
