import math.EventNormalCrossing
import physics.EventAngularBands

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

theorem possible (S : Site) (h : S.vertical = 1/486) :
    ∃ t > 0, ∀ Q, Aligned Q →
      let p := Full.sample (S.experiment Q) t
      zero p = common ∧ shift p = common ∧ target p = reserve := by
  obtain ⟨t,u,a⟩ := crossing_time
  refine ⟨t,u,fun Q q => ?_⟩
  have e := law S q t
  rw [h,a] at e
  exact reverse e

end
end Theory.EventGeometry.Spherical.Normal
