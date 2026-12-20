import math.EventSphericalProfile

/-!
# The shadow criterion for a strictly concave exterior

The test below asks for a real radial velocity at every radius
between the inner endpoint and the observer. It fixes a geometric
threshold without specifying a luminous source or the intensity.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real Orbital

def Cap (pass : Sky → Prop) (s : ℝ) :=
  ∃ (u : Sky) (α : ℝ), α ∈ Ioo 0 (π/2) ∧ sin α ^ 2 = s ∧
    ∀ d, pass d ↔ cos α ≤ u.dot d

theorem boosted_cap {H : ℝ} (h : H ∈ Ioo (0:ℝ) 1) (O : Observer) :
    Cap (fun d => 0 ≤ d.x ∧ d.h^2+(O.Y d)^2 ≤ H*(O.T d)^2)
      (H/(1+(1-H)*O.w^2)) := by
  let e := √(1-H)
  have ep : 0 < e := sqrt_pos.mpr (sub_pos.mpr h.2)
  have es : e^2 = 1-H := sq_sqrt (sub_nonneg.mpr h.2.le)
  let n := √(1+(e*O.w)^2)
  have a : 0 < n := sqrt_pos.mpr (by positivity)
  have b : n^2 = 1+(e*O.w)^2 := sq_sqrt (by positivity)
  let z := e*O.g / n
  have zp : 0 < z := div_pos (mul_pos ep O.pos) a
  have id : 1-z^2 = H/n^2 := by
    rw [show z = e*O.g / n from rfl,div_pow,mul_pow,O.norm]
    field_simp
    rw [b,mul_pow,es]
    ring
  have k : z < 1 := by nlinarith [div_pos h.1 (sq_pos_of_pos a)]
  have t : (1/n)^2 + (-(e*O.w)/n)^2 + 0^2 = 1 := by
    rw [div_pow,div_pow,neg_sq,one_pow,← add_div,← b,div_self (by positivity)]
    norm_num
  have r : cos (arccos z) = z := cos_arccos (by linarith) k.le
  refine ⟨⟨_,_,_,t⟩,arccos z,⟨arccos_pos.mpr k,arccos_lt_pi_div_two.mpr zp⟩,?_,?_⟩
  · rw [sin_sq,r,id,b,mul_pow,es]
  intro d
  have l := mul_pos ep (O.future d)
  have eq : (e*O.T d)^2 = d.x^2+(d.h^2+(O.Y d)^2)-H*(O.T d)^2 := by
    rw [mul_pow,es,← add_assoc,O.null]; ring
  refine Iff.trans (b := e * O.T d ≤ d.x) ?_ ?_
  · constructor
    · rintro ⟨p,u⟩
      rw [← sq_le_sq₀ l.le p,eq]
      linarith
    · intro u
      have v := l.le.trans u
      rw [← sq_le_sq₀ l.le v,eq] at u
      exact ⟨v,by linarith⟩
  · rw [r]
    simp only [Observer.T,z,Sky.dot]
    field_simp
    constructor <;> intro u <;> linarith

namespace Exterior
variable (G : Exterior) {x : ℝ}

def Pass (x : ℝ) (O : Observer) (d : Sky) :=
  0 ≤ d.x ∧ ∀ y ∈ Icc G.h x, ∃ v : ℝ,
    v^2 + x*(d.h^2+(O.Y d)^2)*(G.F y/y) = G.F x * (O.T d)^2

def static (x : ℝ) := G.F x/(x*G.A G.p)

theorem static_range (b : G.p < x) : G.static x ∈ Ioo (0:ℝ) 1 := by
  have a := G.p_pos.trans b
  have v := G.rising _ G.hp.le
  have n : 0 < G.F x := (G.site x b).lapse_pos
  obtain ⟨u,h⟩ := G.optical_maximum (G.hp.trans b).le
  have l := lt_of_le_of_ne u (mt h.mp b.ne')
  rw [static,mem_Ioo,div_lt_iff₀ (mul_pos a v),one_mul,mul_comm]
  exact ⟨by positivity,(div_lt_iff₀ a).mp l⟩

theorem cone (b : G.p < x) (O : Observer) :
    Cap (G.Pass x O) (G.static x/(1+(1-G.static x)*O.w^2)) := by
  have a := G.p_pos.trans b
  have v := G.rising _ G.hp.le
  have eq : G.Pass x O = fun d => 0 ≤ d.x ∧
      d.h^2+(O.Y d)^2 ≤ G.static x*(O.T d)^2 := by
    funext d
    apply propext
    rw [Pass]
    apply and_congr_right
    intro _
    have z : d.h^2+(O.Y d)^2 ≤ G.static x*(O.T d)^2 ↔
        x*(d.h^2+(O.Y d)^2)*G.A G.p ≤ G.F x * (O.T d)^2 := by
      rw [static,div_mul_eq_mul_div,le_div_iff₀ (mul_pos a v)]
      ring_nf
    rw [z]
    constructor
    · intro h
      obtain ⟨w,u⟩ := h G.p ⟨G.hp.le,b.le⟩
      rw [G.photon,mul_div_cancel_left₀ _ G.p_pos.ne'] at u
      exact u ▸ le_add_of_nonneg_left (sq_nonneg w)
    · intro g y hy
      have k := (mul_le_mul_of_nonneg_left (G.optical_maximum hy.1).1
        (show 0 ≤ x*(d.h^2+(O.Y d)^2) by positivity)).trans g
      exact ⟨_,by rw [sq_sqrt (sub_nonneg.mpr k),sub_add_cancel]⟩
  rw [eq]
  exact boosted_cap (G.static_range b) O

theorem moving (b : G.p < x) :
    Cap (G.Pass x (G.site x b).rider) (G.Q x/(x*(G.A G.p-G.A x))) := by
  have u := G.p_pos.trans b
  have v := G.rising _ G.hp.le
  have p := G.intercept_pos b
  have hf : 0 < G.F x := (G.site x b).lapse_pos
  have a : 0 < G.A G.p-G.A x := sub_pos.mpr (G.anti G.hp.le (G.hp.trans b).le b)
  have g := G.cone b (G.site x b).rider
  have e : 0 < 1+(1-G.static x)*(G.site x b).rider.w^2 :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (sub_nonneg.mpr (G.static_range b).2.le) (sq_nonneg _))
  convert g using 1
  rw [div_eq_div_iff (by positivity) e.ne',Site.speed_sq,G.site_q]
  change G.Q x*(1+(1-G.static x)*((√x)^2*G.A x/G.Q x)) = _
  rw [sq_sqrt u.le,static]
  field_simp
  unfold Q
  ring

end Exterior
end
end Theory.EventGeometry.Spherical
