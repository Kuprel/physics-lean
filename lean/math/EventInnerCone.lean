import math.EventInnerBarrier

/-!
# The optical test on the perturbed exterior

The criterion is the existence of real radial velocities from the
inner endpoint to the observer. It uses the same local boost in every
profile. The orbit at six is in the unchanged region.
-/

namespace Theory.EventGeometry.Orbital.Interior
noncomputable section
open Set Real

def Pass (f : ℝ → ℝ) (O : Observer) (d : Sky) :=
  0 ≤ d.x ∧ ∀ x ∈ Icc (2:ℝ) 6, ∃ v : ℝ,
    v^2 + 6^2*(d.h^2+(O.Y d)^2)*potential f x = f 6 * (O.T d)^2

variable {c : ℝ} (hc : 0 ≤ c) (O : Observer)

def fraction (c : ℝ) := 1/(2*(1+c))
def edge (c : ℝ) := √(1-fraction c)

include hc

theorem bounds : fraction c ∈ Ioo 0 1 := by
  rw [fraction,mem_Ioo]
  exact ⟨by positivity,(div_lt_one (by positivity : 0 < 2*(1+c))).mpr (by linarith)⟩

theorem pass_iff (d : Sky) :
    Pass (lapse c) O d ↔ 0 ≤ d.x ∧ d.h^2+(O.Y d)^2 ≤ fraction c * (O.T d)^2 := by
  have k : 0 < 1+c := by positivity
  have a : lapse c 6 = 2/3 := by rw [outside c (by norm_num),Orbit.lapse]; norm_num
  have b : d.h^2+(O.Y d)^2 ≤ fraction c * (O.T d)^2 ↔
      6^2*(d.h^2+(O.Y d)^2)*((1+c)/27) ≤ lapse c 6 * (O.T d)^2 := by
    rw [fraction,a]
    field_simp
    constructor <;> intro h <;> linarith
  rw [b,Pass]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨v,e⟩ := h 3 (by norm_num)
    rw [peak] at e
    exact e ▸ le_add_of_nonneg_left (sq_nonneg v)
  · intro h x hx
    have t := (mul_le_mul_of_nonneg_left (bound hc hx.1)
      (show 0 ≤ 6^2*(d.h^2+(O.Y d)^2) from by positivity)).trans h
    exact ⟨_,by rw [sq_sqrt (sub_nonneg.mpr t),sub_add_cancel]⟩

theorem edge_pos : 0 < edge c := sqrt_pos.mpr (sub_pos.mpr (bounds hc).2)
theorem edge_sq : edge c ^ 2 = 1-fraction c := sq_sqrt (sub_nonneg.mpr (bounds hc).2.le)

theorem test (d : Sky) : Pass (lapse c) O d ↔ edge c * O.T d ≤ d.x := by
  have b := mul_pos (edge_pos hc) (O.future d)
  rw [pass_iff hc]
  have e : (edge c * O.T d)^2 = d.x^2 + (d.h^2+(O.Y d)^2) - fraction c*(O.T d)^2 := by
    rw [mul_pow,edge_sq hc,← add_assoc,O.null]; ring
  constructor
  · rintro ⟨p,h⟩
    rw [← sq_le_sq₀ b.le p,e]
    linarith
  · intro h
    have a := b.le.trans h
    refine ⟨a,?_⟩
    rw [← sq_le_sq₀ b.le a,e] at h
    linarith

end
end Theory.EventGeometry.Orbital.Interior
