import FromAxioms.AdSGravity

/-!
# What fixes the sign in the anti-de Sitter example?

Leave Λ free in the vacuum equation. In a smooth Poincaré chart the metric
alone fixes its value in every dimension. In the three-dimensional Bondi
family with radially constant boundary data, one off-diagonal component
already fixes Λ, before imposing boundary conservation. The choice to use
these geometries and the vacuum equation is physical input.
-/

namespace FromAxioms.VacuumConstant
open Curvature AntiDeSitter
noncomputable section

theorem poincare_iff (d : ℕ) {L : ℝ} (hL : L ≠ 0) (Λ : ℝ) :
    einstein (smoothD (d + 1)) (leviCivita (smoothD (d + 1)) (ads d L) (adsInv d L))
      (ads d L) (adsInv d L) + Λ • ads d L = 0 ↔ Λ = cosmological d L := by
  have hn : ads d L ≠ 0 := by
    intro he
    have h := smooth_inverse d hL
    rw [he, zero_mul] at h
    exact zero_ne_one h
  constructor
  · intro h
    exact (smul_left_inj hn).mp (add_left_cancel (h.trans (smooth_ads_einstein d hL).symm))
  · rintro rfl
    exact smooth_ads_einstein d hL

open AdSGravity

theorem bondi_iff {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℝ A]
    {r u P Q : A} {δ : Fin 3 → Derivation ℝ A A} {L : ℝ}
    (H : Chart r u δ) (hL : L ≠ 0) (hP : δ 1 P = 0) (hQ : δ 1 Q = 0) (Λ : ℝ) :
    einstein δ (leviCivita δ (bulk r P Q L) (bulkInv r u P Q L))
      (bulk r P Q L) (bulkInv r u P Q L) + Λ • bulk r P Q L = 0 ↔
    Λ = -1 / L ^ 2 ∧ Λ < 0 ∧ Conserved P Q δ := by
  have hv := vacuum_iff_conserved _ _ _ _ _ _ H hL hP hQ
  constructor
  · intro he
    have hr := he
    rw [bulk_connection _ _ _ _ _ _ H hL,
      einstein_iff_ricci _ _ _ _ (bulk_symm _ _ _ _) (bulk_inverse _ _ _ _ _ _ H hL),
      bulk, smul_smul] at hr
    have hd := ricci_defect _ _ _ _ _ H hP hQ
    rw [hr] at hd
    have hx := congrArg (fun m : Mat A => m 0 1) hd
    have hcomp : (2 * Λ * L ^ 2) • r + (2 : A) * r = 0 := by
      simpa [AdSGravity.metric, BTZ.metric] using hx
    have hn : r ≠ 0 := left_ne_zero_of_mul_eq_one H.unit
    have hs : (2 * Λ * L ^ 2) • r = (-2 : ℝ) • r := by
      rw [neg_smul, two_smul]
      rw [two_mul r] at hcomp
      exact eq_neg_of_add_eq_zero_left hcomp
    have hΛ : Λ = -1 / L ^ 2 := by
      have hb := (smul_left_inj hn).mp hs
      rw [eq_div_iff (pow_ne_zero 2 hL)]
      linarith
    rw [hΛ] at he ⊢
    exact ⟨rfl, div_neg_of_neg_of_pos (by norm_num) (by positivity), hv.mp he⟩
  · rintro ⟨rfl,_,h⟩
    exact hv.mpr h

end
end FromAxioms.VacuumConstant
