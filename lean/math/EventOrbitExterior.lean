import math.EventOrbitFamily
import math.EventSphericalSize

/-!
# The one-orbit family has a regular optical exterior

There is a unique optical maximum in the exterior. Both tangential
energy inequalities hold strictly, the radial one is saturated and
the lapse tends to one. The clock is at squared radius s.
-/
namespace Theory.EventGeometry.Spherical.Family
noncomputable section
open Real Set Filter Topology

variable (m : Family)

theorem roots (w : 0 < m.q 1) :
    ∃ h p : ℝ, 0 < h ∧ h < p ∧ p < 1 ∧ m.f h = 0 ∧ m.q p = 0 := by
  have y : 0 < m.f 1 := by
    rw [q] at w
    linarith only [w,mul_pos m.hs (m.rising one_pos)]
  let r := min (m.c/2) (1/2)
  have v := m.hc
  have u : 0 < r := lt_min (by positivity) (by norm_num)
  have v₁ : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have a : m.f r < 0 := by
    have o : 1 < m.c/r := by rw [lt_div_iff₀ u]; linarith [show r ≤ m.c/2 from min_le_left _ _]
    have k := m.hk
    have b := m.hb
    exact (sub_le_self _ (by positivity : 0 ≤ m.b*r^2/(r+m.k)^3)).trans_lt (sub_neg.mpr o)
  have g : ContinuousOn m.f (Icc r 1) :=
    fun _ h => (m.first (u.trans_le h.1)).continuousAt.continuousWithinAt
  obtain ⟨h,hv,he⟩ := intermediate_value_Ioo v₁.le g (show 0 ∈ Ioo (m.f r) (m.f 1) from ⟨a,y⟩)
  have z := u.trans hv.1
  have b : m.q h < 0 := by
    rw [q,he,zero_sub]
    exact neg_neg_of_pos (mul_pos (mul_pos m.hs (sq_pos_of_pos z)) (m.rising z))
  have l : ContinuousOn m.q (Icc h 1) := by
    intro x hx
    have k := (m.first (z.trans_le hx.1)).continuousAt
    have j := (m.second (z.trans_le hx.1)).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold q
    fun_prop
  obtain ⟨p,hp,pe⟩ := intermediate_value_Ioo hv.2.le l (show 0 ∈ Ioo (m.q h) (m.q 1) from ⟨b,w⟩)
  exact ⟨h,p,z,hp.1,hp.2,he,pe⟩

def H (w : 0 < m.q 1) := (m.roots w).choose
def P (w : 0 < m.q 1) := (m.roots w).choose_spec.choose

variable (w : 0 < m.q 1)

theorem details : 0 < m.H w ∧ m.H w < m.P w ∧ m.P w < 1 ∧
    m.f (m.H w) = 0 ∧ m.q (m.P w) = 0 := (m.roots w).choose_spec.choose_spec

theorem first_x {x : ℝ} (h : 0 < x) : HasDerivAt (m.f ∘ m.u) (m.a (m.u x)) x := by
  have v := m.pos h
  have p := m.hs
  apply ((m.first v).comp (h:=m.u) x (m.coord h)).congr_deriv
  field_simp

theorem second_x {x : ℝ} (h : 0 < x) : HasDerivAt (m.a ∘ m.u) (m.j (m.u x)) x := by
  have v := m.pos h
  have p := m.hs
  apply ((m.second v).comp (h:=m.u) x (m.coord h)).congr_deriv
  field_simp

theorem inner_pos : 0 < m.s * (m.H w)^2 := mul_pos m.hs (sq_pos_of_pos (m.details w).1)

theorem peak_pos : 0 < m.P w := (m.details w).1.trans (m.details w).2.1

def model : Exterior where
  h := m.s*(m.H w)^2
  p := m.s*(m.P w)^2
  F := m.f ∘ m.u
  A := m.a ∘ m.u
  J := m.j ∘ m.u
  hh := m.inner_pos w
  hp := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (m.details w).2.1 (m.details w).1.le
    (by decide : 2 ≠ 0)) m.hs
  horizon := by rw [Function.comp_apply,m.at_param (m.details w).1.le,(m.details w).2.2.2.1]
  photon := by
    rw [Function.comp_apply,Function.comp_apply,m.at_param (m.peak_pos w).le]
    exact sub_eq_zero.mp (m.details w).2.2.2.2
  first _ h := m.first_x ((m.inner_pos w).trans_le h)
  second _ h := m.second_x ((m.inner_pos w).trans_le h)
  rising _ h := m.rising (m.pos ((m.inner_pos w).trans_le h))
  falling _ h := m.falling (m.pos ((m.inner_pos w).trans_le h))
  bounded _ h := m.bounded (m.pos ((m.inner_pos w).trans_le h))

theorem outer : (m.model w).p < m.s := by
  exact mul_lt_of_lt_one_right m.hs (pow_lt_one₀ (m.peak_pos w).le (m.details w).2.2.1
    (by decide : 2 ≠ 0))

theorem coefficients {t : ℝ} (v : 0 < t) :
    (m.model w).D (m.s*t^2) = 3*m.k*m.b*t^2/(t+m.k)^4 ∧
    (m.model w).T (m.s*t^2) = (m.model w).D (m.s*t^2)*((t-m.k)/(t+m.k)) := by
  have h := m.hs
  have k := m.hk
  simp only [Exterior.D,Exterior.T,model,Function.comp_apply,m.at_param v.le,
    densityTerm,pressureTerm,f,a,j]
  constructor <;> field_simp <;> ring

theorem strict {x : ℝ} (h : (m.model w).h ≤ x) :
    0 < (m.model w).D x ∧ 0 < (m.model w).D x + (m.model w).T x ∧
      (m.model w).T x < (m.model w).D x := by
  have v := (m.model w).hh.trans_le h
  have u := m.pos v
  have b := m.hb
  have k := m.hk
  have e := m.coefficients w u
  rw [m.param v] at e
  have g : 0 < (m.model w).D x := by rw [e.1]; positivity
  have y : 0 < m.u x + m.k := add_pos u k
  rw [e.2,← mul_one_add]
  refine ⟨g,mul_pos g ?_,mul_lt_of_lt_one_right g ?_⟩
  · rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ y]; linarith only [u]
  · rw [div_lt_iff₀ y]; linarith only [k]

theorem dominant : (m.model w).Dominant :=
  ⟨⟨fun _ h => (m.strict w h).1.le,fun _ h => (m.strict w h).2.1.le⟩,
    fun _ h => (m.strict w h).2.2.le⟩

end
end Theory.EventGeometry.Spherical.Family
