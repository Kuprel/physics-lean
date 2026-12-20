import math.EventNormalPair
import math.EventAngularBands

/-!
# An untimed comparison with equal probabilities

If the normal reference and its position-shifted comparison agree,
the displacement response is exactly minus one half. A specified
common value fixes the tide. Neither a time window nor a count
of periods is necessary.
-/
namespace Theory.EventGeometry.Spherical.Normal
noncomputable section
open Real Set Orbital JacobiEvolution Coupled

def common := exp (-π*(2429/1944 : ℝ))
def reserve := exp (-π*(1+((1/486:ℝ)^2-1/486)/4))

theorem nominal : Relational.cost common = 2429/1944 := by
  rw [Relational.cost,common,log_exp]
  field_simp

theorem exact_pair {v b x y z : ℝ} (h : PairLaw v b x y z) (u : x = common) (w : y = common) :
    v = 1/486 ∧ b = -(1/2) ∧ z = reserve := by
  obtain ⟨m,e⟩ := h.equal (w.trans u.symm)
  rw [u,nominal] at e
  have k : v = 1/486 := by linarith only [e]
  exact ⟨k,m,by rw [h.other,k,m,reserve]; congr 1; ring⟩

theorem reverse {x y z : ℝ} (h : PairLaw (1/486) (-(1/2)) x y z) :
    x = common ∧ y = common ∧ z = reserve := by
  rw [h.plain,h.displaced,h.other,common,reserve]
  norm_num

theorem crossing_time : ∃ t > 0, drift (1/486) t = -(1/2) := by
  let u := √(1/486:ℝ)
  have p : 0 < u := by unfold u; positivity
  have k : u < 2 := by
    rw [show u = √(1/486:ℝ) from rfl,sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have w : -u/2 ∈ Ioo (sin (3*π/2)) (sin (2*π)) := by
    rw [show 3*π/2 = π/2+π by ring,sin_add_pi,sin_pi_div_two,sin_two_pi]
    constructor <;> linarith
  obtain ⟨z,h,v⟩ := intermediate_value_Ioo (by linarith [pi_pos] : 3*π/2 ≤ 2*π)
    continuous_sin.continuousOn w
  exact ⟨z/u,div_pos (by linarith [h.1,pi_pos]) p,by
    change sin (u*(z/u))/u = _
    rw [mul_div_cancel₀ _ p.ne',v]
    field_simp⟩

theorem possible (S : Site) (h : S.vertical = 1/486) :
    ∃ t > 0, ∀ Q, Aligned Q →
      let p := Full.sample (S.experiment Q) t
      zero p = common ∧ shift p = common ∧ target p = reserve := by
  obtain ⟨t,u,a⟩ := crossing_time
  refine ⟨t,u,fun Q q => ?_⟩
  have e := law S q t
  rw [h,a] at e
  exact reverse e

theorem angle {α : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2)) (h : sin α^2 = 3/13) :
    28.70 < degrees α ∧ degrees α < 28.72 :=
  degree_interval p ⟨h.ge,h.le⟩ (by norm_num)
    (by norm_num [lowTest]) (by norm_num [highTest])

end
end Theory.EventGeometry.Spherical.Normal
