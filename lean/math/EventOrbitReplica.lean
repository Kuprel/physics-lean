import math.EventOrbitExterior
import math.EventOrbitParameters
import math.EventOrbitTrace

/-!
# A non-vacuum replica for any single vacuum orbit

The cancellation fixes k. The density d can then be chosen
sufficiently small and positive. The profile and squared orbital
radius reproduce all three tidal eigenvalues and the rotation.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set Filter Topology

namespace Family
variable (m : Family) (w : 0 < m.q 1)

theorem normalized : Tendsto (m.model w).F atTop (𝓝 1) := by
  have t : Tendsto m.u atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const m.hs)
  have v : Tendsto (fun x => 1 - (m.c+m.b)/m.u x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=m.c+m.b)).div_atTop t)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' v tendsto_const_nhds
  · filter_upwards [t.eventually (eventually_gt_atTop 0)] with x hx
    have k := m.hk
    have b := m.hb
    change 1-_ ≤ m.f (m.u x)
    generalize m.u x = z at hx ⊢
    have l : m.b*z^2/(z+m.k)^3 ≤ m.b/z := by
      rw [div_le_div_iff₀ (by positivity) hx]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le
        (le_add_of_nonneg_right k.le) 3) b.le]
    rw [add_div,f]
    linarith only [l]
  · filter_upwards [t.eventually (eventually_gt_atTop 0)] with x h
    exact m.bounded h

theorem lab :
    (m.model w).F m.s = m.f 1 ∧ (m.model w).A m.s = m.a 1 ∧
    (m.model w).Q m.s = m.q 1 ∧
    (m.model w).T m.s = (m.model w).D m.s*((1-m.k)/(1+m.k)) := by
  have e : m.u m.s = 1 := by simpa using m.at_param (v:=1) (by norm_num)
  have t := (m.coefficients w (t:=1) one_pos).2
  rw [one_pow,mul_one] at t
  refine ⟨?_,?_,?_,t⟩ <;> simp [Exterior.Q,model,e,q]

theorem balanced (e : m.f 1*((1-m.k)/(1+m.k)) = -(m.s*m.a 1)) :
    ((m.model w).site m.s (m.outer w)).balanced := by
  obtain ⟨f,a,_,t⟩ := m.lab w
  rw [(m.model w).balance,f,a,t,mul_left_comm (m.f 1),e,mul_neg,add_neg_cancel]

end Family

namespace Parameters

private theorem adjust {s k b c u q d : ℝ} (p : 0 < s) (y : 0 < k)
    (u₁ : 3*u = 1-q-d) (b₁ : b = d*(1+k)^4/(3*k))
    (c₁ : c = 1-q-u-b/(1+k)^3) :
    s*((c+b*(1-2*k)/(1+k)^4)/(2*s)) = u := by
  rw [c₁,b₁]
  field_simp
  linear_combination -3*k*u₁

theorem build {r v : ℝ} (h : 0 < r) (l : r < 1) (p : 0 < v) :
    ∃ m : Family, m.q 1 = r ∧ m.a 1 = v ∧
      m.f 1*((1-m.k)/(1+m.k)) = -(m.s*m.a 1) := by
  obtain ⟨d,_,u,y,w,t⟩ := choose h l
  let m : Family := ⟨z r d/v,k r d,b r d,c r d,div_pos u p,y,w,t⟩
  have f : m.f 1 = r+z r d := by
    simp only [Family.f,m,div_one,one_pow,mul_one,c]
    ring
  have g : m.s*m.a 1 = z r d := by
    simp only [Family.a,one_pow,div_one]
    exact adjust m.hs m.hk (d:=d) (q:=r) (by rw [z]; ring) rfl rfl
  refine ⟨m,?_,?_,?_⟩
  · rw [Family.q,one_pow,mul_one,f,g,add_sub_cancel_right]
  · apply mul_left_cancel₀ m.hs.ne'
    rw [g]
    exact (div_mul_cancel₀ _ p.ne').symm
  · rw [f,g,← mul_div_assoc,div_eq_iff (show 1+m.k ≠ 0 from (add_pos one_pos m.hk).ne')]
    change (r+z r d)*(1-k r d) = -(z r d)*(1+k r d)
    unfold k
    field_simp
    ring

end Parameters
end
end Theory.EventGeometry.Spherical
