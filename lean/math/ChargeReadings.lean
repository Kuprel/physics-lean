import math.TorusReadings
import math.StaticResponse

/-!
# Charged species and static exchange from the A19 family scan

Charges in the scan are in units of one weak transition. The two
members of a weak pair cannot both have charge magnitude below 1/2.
In a minimal family one can choose a colour triplet with this bound
and matching readings for both hands. No anomaly or polarization
test is needed for that choice. The pickup tests further identify
the colourless charged lepton.

The exchange results use the static Dirac current and the Maxwell
energy of the project. The charge unit remains an arbitrary positive
scale, and no particle mass or value of the fine-structure constant
is inferred from the scan.
-/

namespace Theory.ChargeReadings
noncomputable section
open Charges ChiralCharges FamilyReadings
open PhysicalInputs (Charged)
open QEDScattering Matrix

variable {l : List Kind}

/-- A charge and its colour label occur on both sides of the scan. -/
def paired (l : List Kind) (c i : ℕ) (q : ℝ) : Prop :=
  (⟨c,i,q⟩ : Reading) ∈ scan (leftKinds l) ∧
  (⟨c,i,q⟩ : Reading) ∈ scan (rightKinds l)

theorem half_bound (q : ℝ) : 1 / 2 ≤ |q| ∨ 1 / 2 ≤ |down q| := by
  by_cases h : 1 / 2 ≤ |q|
  · exact Or.inl h
  · right
    apply le_trans _ (neg_le_abs (down q))
    unfold down
    linarith [le_abs_self q]

theorem charged_of_bound {q : ℝ} (h : 1 / 2 ≤ |q|) : Charged q :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) h)

/-- One observed transition already suffices, even without a census,
minimality, a weight bound or a handedness test. -/
theorem transition {k : Kind} (hk : k ∈ l) (hc : 0 < k.colours)
    (hp : 1 < k.partners) :
    ∃ r ∈ scan l, Charged r.charge ∧ 1 / 2 ≤ |r.charge| := by
  have mem (i : ℕ) (hi : i < k.partners) :
      (⟨k.colours,0,Q k i⟩ : Reading) ∈ scan l :=
    List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨0,List.mem_range.mpr hc,rfl⟩⟩⟩
  have step : down (Q k 0) = Q k 1 := by
    simp [down, Q, third]
    ring
  rcases half_bound (Q k 0) with h | h
  · exact ⟨_, mem 0 (by omega), charged_of_bound h, h⟩
  · rw [step] at h
    exact ⟨_, mem 1 hp, charged_of_bound h, h⟩

/-- Every right singlet in the measured list has a matching left
reading for each colour. The unmatched state is on the left. -/
theorem singlet_pair (h : Measurements l) {c i : ℕ} {q : ℝ}
    (hk : singlet c q ∈ l) (hi : i < c) : paired l c i q := by
  have hm : singlet c q ∈ rightKinds l :=
    List.mem_filter.mpr ⟨hk, by simp [singlet]⟩
  have hr : (⟨c,i,q⟩ : Reading) ∈ scan (rightKinds l) := by
    refine List.mem_flatMap.mpr ⟨_, hm, ?_⟩
    rw [singlet_modes (by rfl : (singlet c q).partners = 1)]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  obtain ⟨_,_,b,_,_,_,p⟩ := populations h
  exact ⟨p.mem_iff.mpr (List.mem_cons_of_mem (upper b) hr), hr⟩

/-- The current comes from a rest spinor satisfying the free Dirac
equation. Its time component recovers the chosen physical charge. -/
theorem rest_source (a m : ℝ) :
    dirac m ![m,0,0,0] *ᵥ restIn = 0 ∧
    chargeCurrent a restIn = ![a,0,0,0] :=
  ⟨(rest_external m).1, (restCurrent_eq_chargeCurrent a).symm.trans (rest_current a)⟩

theorem positive_exchange {a : ℝ} (ha : Charged a)
    (ξ : ℝ) (k : Four) (h0 : k 0 = 0)
    (hk : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≠ 0) :
    0 < exchange ξ k (chargeCurrent a restIn) (chargeCurrent a restIn) ∧
    exchange ξ k (chargeCurrent a restIn) (chargeCurrent a restIn) =
      a ^ 2 / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  rw [(rest_source a 0).2, sq a]
  exact ⟨PhysicalInputs.like_charge_exchange ξ a ha k h0 hk, static_exchange ξ a a k h0⟩
end
end Theory.ChargeReadings
