import Mathlib
import math.Irreducible

/-!
# The finite upper endpoint of an empty spectral interval
-/
namespace Theory.SpectralMass
noncomputable section
open Set

/-- Widths of the intervals above zero which contain no point of the spectrum. -/
def widths (S : Set ℝ) : Set ℝ := {d | 0 < d ∧ Disjoint S (Ioo 0 d)}

variable {S : Set ℝ} {d e : ℝ}

theorem width_le (hd : d ∈ widths S) (he : e ∈ S) (hp : 0 < e) : d ≤ e :=
  le_of_not_gt fun h => disjoint_left.mp hd.2 he ⟨hp,h⟩

/-- A positive spectral value rules out an infinite mass, including when
the positive part consists only of continuous spectrum. -/
theorem bounded_iff : BddAbove (widths S) ↔ ∃ e ∈ S, 0 < e := by
  constructor
  · rintro ⟨M,hM⟩
    by_contra! h
    let d := max M 0 + 1
    have a : M < d := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have b : 0 < d := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    exact a.not_ge (hM (show d ∈ widths S from
      ⟨b, disjoint_left.mpr fun x hx hx' => hx'.1.not_ge (h x hx)⟩))
  · rintro ⟨e,he,hp⟩
    exact ⟨e, fun _ hd => width_le hd he hp⟩

/-- The open interval at the supremal width is still empty. -/
theorem greatest (hne : (widths S).Nonempty) (hb : BddAbove (widths S)) :
    IsGreatest (widths S) (sSup (widths S)) := by
  obtain ⟨d,hd⟩ := hne
  refine ⟨⟨hd.1.trans_le (le_csSup hb hd),disjoint_left.mpr ?_⟩,fun _ h => le_csSup hb h⟩
  exact fun e he hh => hh.2.not_ge (csSup_le ⟨d,hd⟩ (fun _ h => width_le h he hh.1))

theorem finite_mass_iff :
    ((∃ e ∈ S, 0 < e) ∧ ∃ d : ℝ, 0 < d ∧ Disjoint S (Ioo 0 d)) ↔
      (widths S).Nonempty ∧ BddAbove (widths S) ∧ 0 < sSup (widths S) := by
  rw [← bounded_iff]
  constructor
  · rintro ⟨b,n⟩
    exact ⟨n,b,(greatest n b).1.1⟩
  · exact fun h => ⟨h.2.1,h.1⟩

/-- For closed spectra the upper endpoint is a spectral value. The claim
does not require any spectral value to be an isolated eigenvalue. -/
theorem least_positive (closed : IsClosed S) (hne : (widths S).Nonempty)
    (hb : BddAbove (widths S)) : IsLeast (S ∩ Ioi 0) (sSup (widths S)) := by
  obtain ⟨e,he,hp⟩ := bounded_iff.mp hb
  have g := greatest hne hb
  let m := sSup (widths S)
  have eq : S ∩ Ioi 0 = S ∩ Ici m := by
    ext x
    exact ⟨fun h => ⟨h.1, width_le g.1 h.1 h.2⟩,fun h => ⟨h.1,g.1.1.trans_le h.2⟩⟩
  have c : IsClosed (S ∩ Ioi 0) := eq.symm ▸ closed.inter isClosed_Ici
  have a := c.isLeast_csInf ⟨e,he,hp⟩ ⟨0,fun _ h => le_of_lt h.2⟩
  have b : sInf (S ∩ Ioi 0) ∈ widths S :=
    ⟨a.1.2,disjoint_left.mpr fun x hx h => h.2.not_ge (a.2 ⟨hx,h.1⟩)⟩
  rw [← le_antisymm (g.2 b) (width_le g.1 a.1.1 a.1.2)]
  exact a

/-- Each parameter admits a model with a nonnegative spectrum containing
zero and a positive energy, with an empty open interval just above zero.
The positive energy supplies the finite upper bound on possible widths. -/
def massGap {G : Type} (YM : G → Type*) (spec : (g : G) → YM g → Set ℝ) : Prop :=
  ∀ g, ∃ T : YM g, 0 ∈ spec g T ∧ spec g T ⊆ Ici 0 ∧ (∃ e ∈ spec g T, 0 < e) ∧
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint (spec g T) (Ioo 0 Δ)

end
end Theory.SpectralMass
