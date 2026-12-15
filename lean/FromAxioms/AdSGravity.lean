import FromAxioms.BTZ

/-!
# The AdS₃ Einstein equation in ingoing Bondi coordinates

On the angular cover use t, q = log r, x, with the radius L factored out. In this
coordinate gauge start with **two arbitrary functions of all three coordinates**.

    ds²/L² = (4P - r²) dt² + 2r dt dq + 4Q dt dx + r² dx².

The ansatz fixes more than the coordinates. Since dq = dr/r, the term 2r dt dq is
2 dt dr, so g_tr = 1: in Bondi's notation the function β in e^(2β) is zero. The other
conditions g_rr = 0, g_rx = 0 and g_xx = r² are the Bondi gauge. In the general
treatment of Barnich and coauthors the rr equation and the boundary conditions force
β = 0. Here β = 0 is part of the ansatz.

First the radial equations constrain Q and P. Once the growing solution for Q is
excluded by the flat boundary condition, the remaining equations are exactly the two
conservation equations of a traceless stress tensor in one space and one time dimension.
All curvature in this calculation is computed from the metric in `Curvature`.

This is a classical correspondence in a fixed gauge. It does not include quantization.
-/

namespace FromAxioms.AdSGravity

open Matrix hiding scalar
open FromAxioms.Curvature

abbrev Mat (A : Type*) := Matrix (Fin 3) (Fin 3) A

variable {A : Type*} [CommRing A] (r u P Q : A)

/-- The unit-radius metric in Bondi gauge. The coordinate order is (t, q, x).
It has g_rr = g_rx = 0 and g_xx = r², which is the Bondi gauge. It also sets g_tr = 1,
that is Bondi's β = 0, which is assumed here rather than derived. -/
def metric : Mat A := BTZ.metric 1 (4 * P) (-(2 * Q)) r

def inverse : Mat A := BTZ.inverse 1 (4 * P) (-(2 * Q)) r u

theorem metric_symm : (metric r P Q)ᵀ = metric r P Q := BTZ.metric_symm _ _ _ _
theorem metric_inverse (hu : r * u = 1) : metric r P Q * inverse r u P Q = 1 :=
  BTZ.metric_inverse _ _ _ _ _ hu

/-- Keep first derivatives as separate arguments for the algebraic calculation.
Subscripts 0, 1, 2 stand for the time, radial and spatial derivatives. -/
def symbols (P₀ P₁ P₂ Q₀ Q₁ Q₂ : A) : Fin 3 → Mat A :=
  let F := r ^ 2 - 4 * P + 4 * Q ^ 2 * u ^ 2
  let H := r - 2 * P₁ * u
  let V := Q₀ - P₂
  ![!![H, 0, -(u * Q₁);
       F * (1 - 2 * P₁ * u ^ 2) - 4 * Q * u ^ 3 * V + 2 * P₀ * u,
         -H - 2 * Q * u ^ 3 * Q₁, 2 * P₂ * u - F * u ^ 2 * Q₁;
       -2 * Q * u ^ 2 * H + 2 * V * u ^ 2, u ^ 2 * Q₁, 2 * Q * u ^ 3 * Q₁],
    !![0, 0, 0; -H - 2 * Q * u ^ 3 * Q₁, 1, u * (Q₁ - 2 * Q); u ^ 2 * Q₁, 0, 1],
    !![-(u * Q₁), 0, -r;
       2 * P₂ * u - F * u ^ 2 * Q₁, u * (Q₁ - 2 * Q), -F + 2 * Q₂ * u;
       2 * Q * u ^ 3 * Q₁, 1, 2 * Q * u]]

variable [Algebra ℝ A] (δ : Fin 3 → Derivation ℝ A A)

structure Chart : Prop where
  unit : r * u = 1
  radius : ∀ i, δ i r = if i = 1 then r else 0
  reciprocal : ∀ i, δ i u = if i = 1 then -u else 0
  commute : Commuting δ

def connection : Fin 3 → Mat A :=
  symbols r u P Q (δ 0 P) (δ 1 P) (δ 2 P) (δ 0 Q) (δ 1 Q) (δ 2 Q)

theorem torsion_free : TorsionFree (connection r u P Q δ) := by
  intro c i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> rfl

theorem deriv_two (D : Derivation ℝ A A) : D 2 = 0 := by
  simpa using D.map_natCast 2

theorem deriv_four (D : Derivation ℝ A A) : D 4 = 0 := by
  simpa using D.map_natCast 4

theorem compatible (H : Chart r u δ) :
    Compatible δ (connection r u P Q δ) (metric r P Q) := by
  have hu := H.unit
  intro c
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [metric, BTZ.metric, connection, symbols, Matrix.mul_apply, Fin.sum_univ_three,
      Derivation.leibniz, Derivation.leibniz_pow, deriv_two, deriv_four, H.radius] <;> grind

theorem connection_eq (H : Chart r u δ) :
    leviCivita δ (metric r P Q) (inverse r u P Q) = connection r u P Q δ := by
  funext c
  exact (leviCivita_unique δ _ _ _ (metric_symm r P Q) (metric_inverse r u P Q H.unit)
    (torsion_free r u P Q δ) (compatible r u P Q δ H) c).symm

/-- The radial-spatial equation is a homogeneous linear radial equation for Q. -/
theorem radial_Q (H : Chart r u δ) :
    ricci δ (connection r u P Q δ) 2 1 = u * (δ 1 (δ 1 Q) - 2 * δ 1 Q) := by
  have hu := H.unit
  simp [ricci, curvature, connection, symbols, Matrix.mul_apply, Fin.sum_univ_three,
    Derivation.leibniz, deriv_two, H.reciprocal]
  grind

theorem radial_P (H : Chart r u δ) (hQ : δ 1 Q = 0) :
    ricci δ (connection r u P Q δ) 2 2 = -2 * r ^ 2 + 4 * δ 1 P := by
  have hu := H.unit
  have hx : δ 1 (δ 2 Q) = 0 := by rw [H.commute, hQ, map_zero]
  simp [ricci, curvature, connection, symbols, Matrix.mul_apply, Fin.sum_univ_three,
    Derivation.leibniz, Derivation.leibniz_pow, deriv_two, deriv_four,
    H.radius, H.reciprocal, hQ, hx]
  grind

/-! ## Radially constant coefficients -/

/-- The two components of stress conservation in the boundary metric -dt² + dx². -/
def Conserved : Prop := δ 0 P = δ 2 Q ∧ δ 0 Q = δ 2 P

/-- With the radial equations solved, only the two conservation laws and their
derivatives can occur in the Ricci defect. -/
theorem ricci_defect (H : Chart r u δ) (hP : δ 1 P = 0) (hQ : δ 1 Q = 0) :
    ricci δ (connection r u P Q δ) + (2 : A) • metric r P Q =
      !![2 * u * (δ 0 P - δ 2 Q) + 2 * u ^ 2 * δ 2 (δ 0 Q - δ 2 P) +
          4 * Q * u ^ 3 * (δ 0 Q - δ 2 P), 0, 2 * u * (δ 0 Q - δ 2 P);
         0, 0, 0;
         2 * u * (δ 0 Q - δ 2 P), 0, 0] := by
  have hu := H.unit
  have dP : ∀ i, δ 1 (δ i P) = 0 := fun i => by rw [H.commute, hP, map_zero]
  have dQ : ∀ i, δ 1 (δ i Q) = 0 := fun i => by rw [H.commute, hQ, map_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ricci, curvature, connection, symbols, metric, BTZ.metric,
      Matrix.mul_apply, Fin.sum_univ_three, Derivation.leibniz, Derivation.leibniz_pow,
      deriv_two, deriv_four, H.radius, H.reciprocal, hP, hQ, dP, dQ] <;> grind

/-- A dimension-dependent trace identity. It is important here to have both directions. -/
theorem einstein_iff_ricci (Γ : Fin 3 → Mat A) (g gi : Mat A) (hg : gᵀ = g)
    (hi : g * gi = 1) (Λ : ℝ) :
    einstein δ Γ g gi + Λ • g = 0 ↔ ricci δ Γ = (2 * Λ) • g := by
  constructor
  · intro h
    let c : A := (1 / 2 : ℝ) • scalar δ Γ gi - algebraMap ℝ A Λ
    have hr : ricci δ Γ = c • g := by
      unfold einstein at h
      unfold c
      rw [sub_smul, algebraMap_smul]
      rw [← sub_eq_zero]
      convert h using 1
      abel
    have hs : scalar δ Γ gi = c * 3 := by
      simp only [scalar, hr, Matrix.smul_apply, smul_eq_mul]
      calc
        _ = c * ∑ b, ∑ e, gi b e * g b e := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
        _ = c * 3 := by rw [AntiDeSitter.metric_contraction g gi hg hi]; norm_num
    have hh : 2 * ((1 / 2 : ℝ) • scalar δ Γ gi) = scalar δ Γ gi := by
      rw [two_mul, ← two_smul ℝ, smul_smul]
      norm_num
    have he : 2 * c = c * 3 - 2 * algebraMap ℝ A Λ := by
      calc 2 * c = scalar δ Γ gi - 2 * algebraMap ℝ A Λ := by
            unfold c
            rw [mul_sub, hh]
        _ = _ := by rw [hs]
    have hc : c = algebraMap ℝ A (2 * Λ) := by
      rw [map_mul, map_ofNat]
      linear_combination -he
    rw [hr, hc, algebraMap_smul]
  · intro hr
    exact AntiDeSitter.vacuum_of_ricci δ Γ g gi _ _ hg hi hr (by norm_num; ring)

variable (L : ℝ)

noncomputable def bulk : Mat A := L ^ 2 • metric r P Q
noncomputable def bulkInv : Mat A := (1 / L ^ 2) • inverse r u P Q

theorem bulk_symm : (bulk r P Q L)ᵀ = bulk r P Q L := by
  rw [bulk, Matrix.transpose_smul, metric_symm]

theorem bulk_inverse (H : Chart r u δ) (hL : L ≠ 0) :
    bulk r P Q L * bulkInv r u P Q L = 1 := by
  rw [bulk, bulkInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    metric_inverse _ _ _ _ H.unit, show L ^ 2 * (1 / L ^ 2) = (1 : ℝ) by field_simp, one_smul]

theorem bulk_connection (H : Chart r u δ) (hL : L ≠ 0) :
    leviCivita δ (bulk r P Q L) (bulkInv r u P Q L) = connection r u P Q δ := by
  have hc : Compatible δ (connection r u P Q δ) (bulk r P Q L) := by
    intro c
    rw [bulk, dMat_smul_real, compatible _ _ _ _ _ H c, Matrix.mul_smul,
      Matrix.smul_mul, smul_add]
  funext c
  exact (leviCivita_unique δ _ _ _ (bulk_symm _ _ _ _)
    (bulk_inverse _ _ _ _ _ _ H hL) (torsion_free _ _ _ _ _) hc c).symm

/-- Einstein's vacuum equation with negative cosmological constant. -/
def Vacuum : Prop :=
  einstein δ (leviCivita δ (bulk r P Q L) (bulkInv r u P Q L))
    (bulk r P Q L) (bulkInv r u P Q L) + (-1 / L ^ 2) • bulk r P Q L = 0

theorem vacuum_iff (H : Chart r u δ) (hL : L ≠ 0) :
    Vacuum r u P Q δ L ↔
      ricci δ (connection r u P Q δ) + (2 : A) • metric r P Q = 0 := by
  rw [Vacuum, bulk_connection _ _ _ _ _ _ H hL,
    einstein_iff_ricci _ _ _ _ (bulk_symm _ _ _ _) (bulk_inverse _ _ _ _ _ _ H hL),
    bulk, smul_smul, show 2 * (-1 / L ^ 2) * L ^ 2 = (-2 : ℝ) by field_simp, neg_smul,
    two_smul, two_smul, eq_neg_iff_add_eq_zero]

theorem two_unit : IsUnit (2 : A) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
    (by norm_num : (2 : ℝ) ≠ 0)).map (algebraMap ℝ A)

theorem u_unit (H : Chart r u δ) : IsUnit u :=
  isUnit_of_mul_isUnit_right (H.unit.symm ▸ isUnit_one : IsUnit (r * u))

theorem radial_ode (H : Chart r u δ) (hL : L ≠ 0) (h : Vacuum r u P Q δ L) :
    δ 1 (δ 1 Q) = 2 * δ 1 Q := by
  have hc := congrArg (fun g : Mat A => g 2 1) ((vacuum_iff _ _ _ _ _ _ H hL).mp h)
  simpa [radial_Q _ _ _ _ _ H, metric, BTZ.metric, (u_unit _ _ _ H).mul_right_eq_zero,
    sub_eq_zero] using hc

theorem radial_P_zero (H : Chart r u δ) (hL : L ≠ 0) (h : Vacuum r u P Q δ L)
    (hQ : δ 1 Q = 0) : δ 1 P = 0 := by
  have hc := congrArg (fun g : Mat A => g 2 2) ((vacuum_iff _ _ _ _ _ _ H hL).mp h)
  simp [radial_P _ _ _ _ _ H hQ, metric, BTZ.metric] at hc
  have h4 : IsUnit (4 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
      (by norm_num : (4 : ℝ) ≠ 0)).map (algebraMap ℝ A)
  apply h4.mul_right_eq_zero.mp
  linear_combination hc

theorem vacuum_iff_conserved (H : Chart r u δ) (hL : L ≠ 0)
    (hP : δ 1 P = 0) (hQ : δ 1 Q = 0) :
    Vacuum r u P Q δ L ↔ Conserved P Q δ := by
  rw [vacuum_iff _ _ _ _ _ _ H hL, ricci_defect _ _ _ _ _ H hP hQ]
  have h2 := (two_unit (A := A)).mul (u_unit _ _ _ H)
  constructor
  · intro h
    have hq : δ 0 Q = δ 2 P := by
      simpa [h2.mul_right_eq_zero, sub_eq_zero] using congrArg (fun g : Mat A => g 0 2) h
    refine ⟨?_, hq⟩
    simpa [hq, h2.mul_right_eq_zero, sub_eq_zero] using congrArg (fun g : Mat A => g 0 0) h
  · rintro ⟨hp, hq⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp, hq]

end FromAxioms.AdSGravity
