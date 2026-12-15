import FromAxioms.AdSStress

/-!
# Boundary conformal transformations from bulk metric variations

The ingoing chart is the one in AdSGravity. Compute the full Lie derivative, including
the subleading radial correction. The two chiral stress variations have the same third
derivative term. Its coefficient determines the classical central term once the stress
normalization has been fixed. See Barnich and Troessaert, arXiv:1309.0794, §3.
-/

namespace FromAxioms.AdSSymmetry

open FromAxioms.Curvature FromAxioms.AdSGravity FromAxioms.AdSBoundary
open FromAxioms.BTZ (radius reciprocal)

noncomputable section

abbrev Vec (A : Type*) := Fin 3 → A

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℝ A] (δ : Fin 3 → Derivation ℝ A A)

/-- Ordinary coordinate Lie derivative of a covariant two-tensor. -/
def lie (X : Vec A) (g : Mat A) : Mat A := Matrix.of fun i j =>
  ∑ k, (X k * δ k (g i j) + δ i (X k) * g k j + δ j (X k) * g i k)

def bracket (X Y : Vec A) : Vec A := fun i => ∑ k, (X k * δ k (Y i) - Y k * δ k (X i))

theorem lie_smul (X : Vec A) (g : Mat A) (c : ℝ) :
    lie δ X (c • g) = c • lie δ X g := by
  ext i j
  simp [lie, Finset.smul_sum, smul_add]

variable (r u P Q f Y : A)

/-- The two components on the boundary obey the flat conformal Killing equation. -/
def Conformal : Prop := δ 1 f = 0 ∧ δ 1 Y = 0 ∧ Conserved f Y δ

/-- Extension in the radial gauge determined by the angular metric component. -/
def vector : Vec A :=
  ![f, -(δ 2 Y) - u * δ 2 (δ 2 f) - 2 * Q * u ^ 2 * δ 2 f, Y + u * δ 2 f]

def third (D : Derivation ℝ A A) (g : A) := D (D (D g))

/-- Record the variations of 4P and 2Q, the actual two metric components. -/
def changeP : A :=
  4 * f * δ 0 P + 4 * Y * δ 2 P + 8 * δ 2 Y * P + 8 * δ 2 f * Q - 2 * third (δ 2) Y

def changeQ : A :=
  2 * f * δ 0 Q + 2 * Y * δ 2 Q + 4 * δ 2 Y * Q + 4 * δ 2 f * P - third (δ 2) f

theorem variation (H : Chart r u δ) (hP : δ 1 P = 0) (hQ : δ 1 Q = 0)
    (h : Conserved P Q δ) (hc : Conformal δ f Y) :
    lie δ (vector δ u Q f Y) (metric r P Q) =
      !![changeP δ P Q f Y, 0, changeQ δ P Q f Y;
        0, 0, 0; changeQ δ P Q f Y, 0, 0] := by
  obtain ⟨hf, hY, ht, hx⟩ := hc
  have hu := H.unit
  have hr (i : Fin 3) (g : A) (hg : δ 1 g = 0) : δ 1 (δ i g) = 0 := by
    rw [H.commute, hg, map_zero]
  have hd (i : Fin 3) (g : A) : δ 0 (δ i g) = δ i (δ 0 g) := H.commute _ _ _
  have htf := hr 2 f hf
  have htf' := hr 2 (δ 2 f) htf
  have hty := hr 2 Y hY
  have hfx := hd 2 f
  have hfx' := hd 2 (δ 2 f)
  have hyx := hd 2 Y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lie, Fin.sum_univ_three, vector, metric, BTZ.metric, changeP, changeQ, third,
      Derivation.leibniz, Derivation.leibniz_pow, deriv_two, deriv_four,
      H.radius, H.reciprocal, hP, hQ, hf, hY, ht, hx, htf, htf', hty,
      hfx, hfx', hyx, h.2] <;> grind

/-- The coadjoint transformation, in geometric units and multiplied by two. -/
def coadjoint (X T : A) : A := 2 * X * δ 0 T + 4 * δ 0 X * T - third (δ 0) X

theorem chiral_variation (hc : Conformal δ f Y) (h : Conserved P Q δ)
    (hd : Commuting δ) :
    changeP δ P Q f Y + 2 * changeQ δ P Q f Y = 2 * coadjoint δ (f + Y) (P + Q) ∧
    changeP δ P Q f Y - 2 * changeQ δ P Q f Y = 2 * coadjoint δ (f - Y) (P - Q) := by
  obtain ⟨_, _, ht, hx⟩ := hc
  have hf : third (δ 0) f = third (δ 2) Y := by
    rw [third, ht, hd 0 2, hx, hd 0 2, hd 0 2, ht]
    rfl
  have hY : third (δ 0) Y = third (δ 2) f := by
    rw [third, hx, hd 0 2, ht, hd 0 2, hd 0 2, hx]
    rfl
  unfold third at hf hY
  simp only [changeP, changeQ, coadjoint, third, map_add, map_sub, hf, hY]
  simp only [ht, hx, h.1, h.2]
  constructor <;> ring

end Algebra

open FromAxioms.Holography (brownHenneaux)
open FromAxioms.AntiDeSitter (coord coord_deriv)

/-- The standard Virasoro stress transformation for one chirality. -/
def ward (c : ℝ) (X T : Field) :=
  X * D 0 T + 2 * D 0 X * T - (c / 12 : ℝ) • third (D 0) X

theorem normalization (L G : ℝ) (X T : Field) :
    (L / (8 * G)) • coadjoint D X T =
      ward (brownHenneaux L G) X ((L / (4 * G)) • T) := by
  have h : brownHenneaux L G / 12 = L / (8 * G) := by
    unfold brownHenneaux
    ring
  have h' : L / (4 * G) = 2 * (L / (8 * G)) := by ring
  rw [ward, h, h']
  simp [coadjoint, deriv_two, Algebra.smul_def, map_ofNat, Derivation.leibniz]
  ring

def nullCoord : Field := coord 0 + coord 2

theorem cubic_chiral : Chiral 1 (nullCoord ^ 3) := by
  simp [Chiral, D, nullCoord, coord_deriv]

theorem cubic_third : third (D 0) (nullCoord ^ 3) = 6 := by
  have h3 : D 0 (3 : Field) = 0 := by simpa using (D 0).map_natCast 3
  have hh : D 0 nullCoord = 1 := by simp [D, nullCoord, coord_deriv]
  simp [third, Derivation.leibniz, hh, deriv_two, h3]
  ring

/-- Fix the stress by the BTZ energy convention. Even restricting to one chirality,
the coefficient of the third derivative then determines c uniquely. -/
theorem central_charge (L G c : ℝ) :
    (∀ X T : Field, Chiral 1 X → Chiral 1 T →
      (L / (8 * G)) • coadjoint D X T = ward c X ((L / (4 * G)) • T)) ↔
      c = brownHenneaux L G := by
  refine ⟨fun h => ?_, fun hc X T _ _ => hc.symm ▸ normalization L G X T⟩
  have he := h _ 0 cubic_chiral (by simp [Chiral])
  rw [normalization, ward, ward, cubic_third, sub_right_inj] at he
  have hu : IsUnit (6 : Field) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
      (by norm_num : (6 : ℝ) ≠ 0)).map (algebraMap ℝ Field)
  rw [Algebra.smul_def, Algebra.smul_def, hu.mul_left_inj] at he
  have hf : Function.Injective (algebraMap ℝ Field) := (algebraMap ℝ Field).injective
  linarith [hf he]

/-- The mass and spin convention of BTZ fixes the stress scale. In the dimensionless
chart the constant coefficients are P = 2GM and Q = -2GJ/L. That these coefficients
give the BTZ metric of mass M and spin J is `btz_dictionary`. -/
theorem btz_scale (L G β : ℝ) (hL : L ≠ 0) (hG : G ≠ 0) :
    (∀ M J : ℝ, β * (2 * G * M + (-2 * G * J / L)) = (M * L - J) / 2 ∧
      β * (2 * G * M - (-2 * G * J / L)) = (M * L + J) / 2) ↔ β = L / (4 * G) := by
  constructor
  · intro h
    have hh := (h 1 0).1
    simp at hh
    field_simp
    linarith
  · rintro rfl M J
    constructor <;> field_simp <;> ring

/-- **The BTZ dictionary.** Write `L ℓ = 1`, so `ℓ = 1/L`. Take the BTZ metric in its own
ingoing chart, with `k = ℓ²`, `m = 8GM` and `a = 4GJ`, at the radius `L r`. Change
coordinates by `v = L t`, keep `q` up to the constant `log L`, and keep the angle `x`. The
Jacobian is `diag(L, 1, 1)`. The pulled-back metric is `L²` times the Bondi metric of
`AdSGravity` with the constant coefficients `P = 2GM` and `Q = -2GJ ℓ = -2GJ/L`. This ties
the normalization in `btz_scale` to the mass and spin of the BTZ solution. -/
theorem btz_dictionary {A : Type*} [CommRing A] (L ℓ G M J r : A) (hL : L * ℓ = 1) :
    Matrix.transpose (Matrix.diagonal ![L, 1, 1]) *
        BTZ.metric (ℓ ^ 2) (8 * G * M) (4 * G * J) (L * r) * Matrix.diagonal ![L, 1, 1] =
      L ^ 2 • AdSGravity.metric r (2 * G * M) (-(2 * G * J * ℓ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BTZ.metric, AdSGravity.metric, Matrix.mul_apply, Matrix.diagonal_apply]
  · linear_combination (-(L ^ 2 * r ^ 2) * (L * ℓ + 1)) * hL
  · ring
  · linear_combination (-(4 * G * J * L)) * hL
  · ring
  · linear_combination (-(4 * G * J * L)) * hL
  · ring

/-- Directly project the Lie derivative of the physical bulk metric to the two
normalized null stresses. The same c as in the interval and Cardy formulas results. -/
theorem bulk_to_ward {L : ℝ} (hL : L ≠ 0) (G : ℝ) (s : Solutions L) (f Y : Field)
    (hc : Conformal D f Y) :
    let P := s.val.1
    let Q := s.val.2
    let dg := lie D (vector D reciprocal Q f Y) (bulk radius P Q L)
    (1 / (16 * L * G) : ℝ) • (dg 0 0 + 2 * dg 0 2) =
        ward (brownHenneaux L G) (f + Y) ((L / (4 * G)) • (P + Q)) ∧
    (1 / (16 * L * G) : ℝ) • (dg 0 0 - 2 * dg 0 2) =
        ward (brownHenneaux L G) (f - Y) ((L / (4 * G)) • (P - Q)) := by
  obtain ⟨hp, hq, h⟩ := (field_equations hL _ _).mp s.property
  have hv := chiral_variation D _ _ f Y hc h chart.commute
  dsimp only
  rw [bulk, lie_smul, variation _ _ _ _ _ _ _ chart hp hq h hc]
  have he : 1 / (16 * L * G) * L ^ 2 * 2 = L / (8 * G) := by
    by_cases hG : G = 0
    · simp [hG]
    · field_simp
      ring
  simp only [Matrix.smul_apply, mul_smul_comm, ← smul_add, ← smul_sub, smul_smul]
  change (1 / (16 * L * G) * L ^ 2) • (changeP D _ _ f Y + 2 * changeQ D _ _ f Y) =
      _ ∧ (1 / (16 * L * G) * L ^ 2) • (changeP D _ _ f Y - 2 * changeQ D _ _ f Y) = _
  rw [hv.1, hv.2, two_mul, two_mul, ← two_smul ℝ, ← two_smul ℝ, smul_smul, smul_smul, he]
  exact ⟨normalization _ _ _ _, normalization _ _ _ _⟩

end

end FromAxioms.AdSSymmetry
