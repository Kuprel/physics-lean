import math.EinsteinNatural

/-!
# Two evaluations determine a four-dimensional normal-frame tensor law

Read the 11 component at flat data and at one chosen jet. Unequal
readings characterize precisely the laws whose graph can be written
as an Einstein equation with two uniquely determined real constants.
The graph is a relation on mathematical arrays.
-/
namespace Theory.Lovelock
noncomputable section

def probeJet := square (axis 2) (axis 3)

namespace Natural

def offset (T : Natural) : ℝ := T.components 0 1 1
def slope (T : Natural) : ℝ := 2 * (T.components probeJet 1 1 - T.offset)

theorem flat_value (a b : ℝ) : (canonical a b).offset = a := by
  simp [offset,canonical_components,einstein_zero,eta,sign]

theorem unit_value (a b : ℝ) : (canonical a b).components probeJet 1 1 = a + b/2 := by
  simp [probeJet,canonical_components,unit_response,eta,sign]
  ring

theorem response_value (a b : ℝ) : (canonical a b).slope = b := by
  rw [slope,unit_value,flat_value]
  ring

variable (T : Natural)

/-- No limits or derivatives are needed to read the two coefficients. -/
theorem calibrated (q : Jet) (i j : Idx) :
    T.components q i j = T.offset * eta i j + T.slope * einstein q i j := by
  obtain ⟨⟨a,b⟩,h,_⟩ := T.lovelock
  change ∀ q i j, T.components q i j = a * eta i j + b * einstein q i j at h
  have f : T.offset = a := by simp [offset,h,einstein_zero,eta,sign]
  have s : T.slope = b := by
    simp [slope,probeJet,h,unit_response,f,eta,sign]
    ring
  rw [f,s,h]

theorem determine (S : Natural) :
    T.components = S.components ↔
      T.components 0 1 1 = S.components 0 1 1 ∧
      T.components probeJet 1 1 = S.components probeJet 1 1 := by
  constructor
  · intro e
    rw [e]
    exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩
    have o : T.offset = S.offset := a
    have s : T.slope = S.slope := by rw [slope,slope,o,b]
    funext q i j
    rw [T.calibrated,S.calibrated,o,s]

theorem metric_only :
    T.components probeJet 1 1 = T.components 0 1 1 ↔
      ∀ q i j, T.components q i j = T.offset * eta i j := by
  constructor
  · intro e q i j
    have h : T.slope = 0 := by rw [slope,e,offset,sub_self,mul_zero]
    rw [T.calibrated,h,zero_mul,add_zero]
  · intro e
    exact (e _ _ _).trans (e _ _ _).symm

def Represents (Λ κ : ℝ) : Prop :=
  ∀ (q : Jet) (S : Matrix4), T.components q = S ↔
    ∀ i j, einstein q i j + Λ * eta i j = κ * S i j

theorem represents_iff (Λ κ : ℝ) :
    T.Represents Λ κ ↔ κ * T.slope = 1 ∧ κ * T.offset = Λ := by
  constructor
  · intro e
    have f := (e 0 _).mp rfl 1 1
    have s := (e probeJet _).mp rfl 1 1
    simp [T.calibrated,probeJet,unit_response,einstein_zero,eta,sign] at f s
    constructor <;> linarith
  · rintro ⟨b,a⟩ q S
    have hk : κ ≠ 0 := left_ne_zero_of_mul (b.symm ▸ one_ne_zero)
    have e (i j : Idx) :
        einstein q i j + Λ * eta i j = κ * T.components q i j := by
      rw [T.calibrated,mul_add,← mul_assoc,← mul_assoc,b,a,one_mul,add_comm]
    constructor
    · rintro rfl i j
      exact e i j
    · intro hs
      funext i j
      exact mul_left_cancel₀ hk ((e i j).symm.trans (hs i j))

theorem standard_form (hb : T.slope ≠ 0) :
    T.Represents (T.offset / T.slope) T.slope⁻¹ :=
  (T.represents_iff _ _).mpr ⟨inv_mul_cancel₀ hb,by rw [div_eq_mul_inv,mul_comm]⟩

theorem einstein_iff :
    T.components probeJet 1 1 ≠ T.components 0 1 1 ↔
      ∃! c : ℝ × ℝ, T.Represents c.1 c.2 := by
  have s : T.slope ≠ 0 ↔ T.components probeJet 1 1 ≠ T.components 0 1 1 := by
    simp [slope,offset,sub_eq_zero]
  rw [← s]
  constructor
  · intro h
    refine ⟨(T.offset / T.slope,T.slope⁻¹),T.standard_form h,?_⟩
    rintro ⟨Λ,κ⟩ e
    obtain ⟨b,a⟩ := (T.represents_iff Λ κ).mp e
    have k : κ = T.slope⁻¹ := by rw [← one_div,eq_div_iff h,b]
    exact Prod.ext (a.symm.trans (by rw [k,mul_comm,div_eq_mul_inv])) k
  · rintro ⟨⟨Λ,κ⟩,e,_⟩
    have b := ((T.represents_iff Λ κ).mp e).1
    exact right_ne_zero_of_mul (b.symm ▸ one_ne_zero)

/-- Neither the ratio Λ nor the nonzero scale κ is fixed by the
mathematical classification. -/
theorem all_constants (Λ κ : ℝ) (hk : κ ≠ 0) : ∃ T : Natural, T.Represents Λ κ := by
  refine ⟨canonical (Λ/κ) κ⁻¹, (represents_iff _ _ _).mpr ?_⟩
  rw [response_value,flat_value,mul_inv_cancel₀ hk,mul_div_cancel₀ _ hk]
  exact ⟨rfl,rfl⟩

end Natural
end
end Theory.Lovelock
