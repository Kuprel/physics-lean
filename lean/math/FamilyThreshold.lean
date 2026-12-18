import math.FamilyQuartets
import math.BrokenFamily
import math.ChargeTests

/-!
# The exact three-family threshold with one scalar doublet
-/
namespace Theory.FamilyMixing
noncomputable section
open Matrix YukawaSpectrum MassRephasing QuarkPhase
open scoped ComplexConjugate ComplexOrder

open Charges HiggsTerms BrokenFamily

variable {n : ℕ}

/-- All mixing matrices arising from two admissible Yukawa sectors. -/
def attainable (n : ℕ) : Set (Mat n) :=
  {V | ∃ u d : Sector n, mixing u.bases d.bases = V}

theorem one_higgs (u d : Sector n) {v : ℝ} (hv : 0 < v) :
    u.bases.Lᴴ * (doublet v .conjugate (component .up) • u.Y) * u.bases.R =
        diagonal (fun i => (mass v u.Y i : ℂ)) ∧
    d.bases.Lᴴ * (doublet v .direct (component .down) • d.Y) * d.bases.R =
        diagonal (fun i => (mass v d.Y i : ℂ)) ∧
    u.bases.Lᴴ * 1 * d.bases.L = mixing u.bases d.bases := by
  have h := (AnomalyTraces.family_cancel (2/3) (-1)).mpr ⟨rfl,rfl⟩
  have up := selection h .quark .up .conjugate
    ((yukawa h _ _ _).mpr (Or.inl ⟨rfl,rfl,rfl⟩)) v
  have dn := selection h .quark .down .direct
    ((yukawa h _ _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) v
  rw [up.1,dn.1]
  exact ⟨(common_scale u d hv).1,(common_scale u d hv).2,(currents u.bases d.bases).2.2.1⟩

theorem attainable_iff (V : Mat n) : V ∈ attainable n ↔ Vᴴ * V = 1 := by
  constructor
  · rintro ⟨u,d,rfl⟩
    exact (currents u.bases d.bases).2.2.2
  · intro h
    obtain ⟨u,hu⟩ := arbitrary_left (U := (1:Mat n)) (by simp)
    obtain ⟨d,hd⟩ := arbitrary_left h
    exact ⟨u,d,by simp [mixing,hu,hd]⟩

theorem threshold (n : ℕ) : (∃ V ∈ attainable n, violates V) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨V,h,h'⟩
    exact three_needed ((attainable_iff V).mp h) h'
  · intro hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨extra m, (attainable_iff _).mpr (extra_unitary m), extra_violates m⟩

theorem families (n : ℕ) (hn : 0 < n) :
    (Consistent (List.replicate n (family (2/3) (-1))).flatten ∧
      ∃ V ∈ attainable n, violates V) ↔ 3 ≤ n := by
  have h := (ChargeTests.copies_iff hn (family (2/3) (-1))).mpr
    ((charges_forced _ _).mpr ⟨rfl,rfl⟩)
  exact (and_iff_right h).trans (threshold n)

end
end Theory.FamilyMixing
