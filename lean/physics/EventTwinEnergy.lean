import math.EventTwinProfile
import math.EventTwoSkies

/-!
# A non-vacuum member with both dominant energy inequalities

The density is positive throughout. The tangential pressure changes
sign, and its absolute value never exceeds the density. The radial
pressure is fixed by the one-function metric.
-/

namespace Theory.EventGeometry.Spherical.Twin
noncomputable section
open Real Set Filter Topology

def H := inner_root.choose
def P := photon_root.choose

theorem inner : H ∈ Ioo (1/4:ℝ) (1/3) ∧ f H = 0 := inner_root.choose_spec
theorem peak : P ∈ Ioo (1/3:ℝ) (1/2) ∧ f P = 27*P^2*a P := photon_root.choose_spec

theorem hp : 0 < H := lt_trans (by norm_num) inner.1.1
theorem pp : 0 < P := lt_trans (by norm_num) peak.1.1

def model : Exterior where
  h := 27*H^2
  p := 27*P^2
  F := f ∘ coordinate
  A := a ∘ coordinate
  J := j ∘ coordinate
  hh := mul_pos (by norm_num) (sq_pos_of_pos hp)
  hp := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (inner.1.2.trans peak.1.1) hp.le (by decide : 2 ≠ 0))
    (by norm_num)
  horizon := by rw [Function.comp_apply,coordinate_at hp.le,inner.2]
  photon := by rw [Function.comp_apply,Function.comp_apply,coordinate_at pp.le,peak.2]
  first _ h := first (lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hp)) h)
  second _ h := second (lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hp)) h)
  rising _ h := rising (coordinate_pos (lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hp)) h))
  falling _ h := falling (coordinate_pos (lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hp)) h))
  bounded _ h := bounded (coordinate_pos (lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hp)) h))

theorem area_small : model.area < 12*π := by
  have h : 27*H^2 < 3 := by nlinarith [inner.1.2,hp]
  have w := mul_lt_mul_of_pos_right h pi_pos
  change 4*π*(27*H^2) < _
  linarith only [w]

theorem outside : model.p < 27 := by
  change 27*P^2 < 27
  nlinarith [peak.1.2,pp]

theorem source_values {u : ℝ} (k : 0 < u) :
    model.D (27*u^2) = 125*u/(8*(u+4)^3) ∧
    model.T (27*u^2) = 125*u*(2*u-4)/(16*(u+4)^4) := by
  simp only [Exterior.D,Exterior.T,densityTerm,pressureTerm,model,
    Function.comp_apply,coordinate_at k.le,f,a,j]
  constructor <;> field_simp <;> ring

theorem inequalities {x : ℝ} (h : model.h ≤ x) :
    0 < model.D x ∧ 0 < model.D x + model.T x ∧ model.T x < model.D x := by
  have v := model.hh.trans_le h
  have k := coordinate_pos v
  rw [← parameter v,(source_values k).1,(source_values k).2]
  generalize coordinate x = u at k ⊢
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    nlinarith [sq_nonneg u]
  · field_simp
    nlinarith [sq_nonneg u]

theorem dominant : model.Dominant :=
  ⟨⟨fun _ h => (inequalities h).1.le,fun _ h => (inequalities h).2.1.le⟩,
    fun _ h => (inequalities h).2.2.le⟩

theorem peak_lower : 116/2187 ≤ model.A model.p := by
  have h : model.h ≤ 27*(1/2)^2 := by
    change 27*H^2 ≤ _
    nlinarith [inner.1.2,hp]
  have v := (model.optical_maximum h).1
  have e : model.F (27*(1/2)^2) / (27*(1/2)^2) = 116/2187 := by
    change f (coordinate _) / _ = _
    rw [coordinate_at (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [f]
  exact e.ge.trans v

end
end Theory.EventGeometry.Spherical.Twin
