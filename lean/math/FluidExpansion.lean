import math.FlatEvolution

/-!
# Flat expansion with a constant pressure-to-density ratio
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

def index (w : ℝ) := 3*(1+w)/2
def exponent (w : ℝ) := 2/(3*(1+w))

theorem index_pos {w : ℝ} (hw : -1 < w) : 0 < index w := by
  unfold index
  linarith

theorem exponent_eq (w : ℝ) : exponent w = (index w)⁻¹ := by
  simp [exponent,index]

def BigBang (a : ℝ → ℝ) := Tendsto a (𝓝[>] 0) (𝓝 0)

variable {a H ρ p : ℝ → ℝ} {w : ℝ}

theorem Solution.rate_law (s : Solution (Ioi 0) 0 a H ρ p)
    (hp : ∀ t, 0 < t → p t = w*ρ t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt H (-(index w)*H t^2) t := by
  obtain ⟨e,f⟩ := s.equations (mem_Ioi.mpr ht)
  rw [hp _ ht] at f
  refine (s.regular t ht).hasDerivAt.congr_deriv ?_
  unfold index
  linear_combination f / 2 + w/2 * e

theorem Solution.power_derivative (s : Solution (Ioi 0) 0 a H ρ p)
    (k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => a u ^ k) (k * (a t ^ k * H t)) t := by
  have ha := s.scale t ht
  refine ((s.speed t ht).rpow_const (p := k) (.inl ha.ne')).congr_deriv ?_
  rw [rpow_sub_one ha.ne']
  field_simp

theorem Solution.first_integral (s : Solution (Ioi 0) 0 a H ρ p)
    (hp : ∀ t, 0 < t → p t = w*ρ t) {t : ℝ} (ht : 0 < t) :
    a t ^ index w * H t = a 1 ^ index w * H 1 := by
  have d (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun u => a u ^ index w * H u) 0 u := by
    refine ((s.power_derivative (index w) hu).fun_mul (s.rate_law hp hu)).congr_deriv ?_
    ring
  exact constancy isOpen_Ioi isPreconnected_Ioi d ht (show (0:ℝ) < 1 by norm_num)

theorem Solution.affine (s : Solution (Ioi 0) 0 a H ρ p)
    (hp : ∀ t, 0 < t → p t = w*ρ t) (hw : -1 < w) (h0 : BigBang a)
    {t : ℝ} (ht : 0 < t) :
    a t ^ index w = (index w * (a 1 ^ index w * H 1))*t := by
  let k := index w
  let A := k * (a 1 ^ k * H 1)
  let F := fun u : ℝ => a u ^ k - A*u
  have d (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : HasDerivAt F 0 u := by
    refine ((s.power_derivative k hu).sub ((hasDerivAt_id' u).const_mul A)).congr_deriv ?_
    unfold k A
    rw [s.first_integral hp hu,mul_one,sub_self]
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 := (show Tendsto a (𝓝[>] 0) (𝓝 0) from h0).rpow_const
      (.inr (index_pos hw).le)
    simpa [F,k,zero_rpow (index_pos hw).ne'] using
      h1.sub ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul A)
  have he : F t = 0 := by
    apply tendsto_nhds_unique (f := F) _ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact constancy isOpen_Ioi isPreconnected_Ioi d ht hu
  exact sub_eq_zero.mp he

/-- The initial singularity fixes the origin of time. The value at 1
is the only free normalization of the expanding branch. -/
theorem power_law (s : Solution (Ioi 0) 0 a H ρ p)
    (hp : ∀ t, 0 < t → p t = w*ρ t) (hw : -1 < w) (h0 : BigBang a)
    {t : ℝ} (ht : 0 < t) :
    a t = a 1 * t ^ exponent w ∧ H t = exponent w / t ∧
      ρ t = 3 * (exponent w / t)^2 := by
  have ha := s.scale t ht
  have h1 := s.scale 1 (show 0 < (1:ℝ) by norm_num)
  have hK := index_pos hw
  have e := s.affine hp hw h0 ht
  have base := s.affine hp hw h0 zero_lt_one
  rw [mul_one] at base
  have e' : H t = exponent w / t := by
    rw [exponent_eq,eq_div_iff ht.ne',← one_div,eq_div_iff hK.ne']
    apply mul_left_cancel₀ (show a t ^ index w ≠ 0 from (rpow_pos_of_pos ha _).ne')
    calc
      _ = index w * (a t ^ index w * H t) * t := by ring
      _ = _ := by rw [s.first_integral hp ht,← e,mul_one]
  refine ⟨?_,e',?_⟩
  · rw [← base] at e
    rw [exponent_eq,← rpow_rpow_inv ha.le hK.ne',e,mul_rpow (by positivity) ht.le,
      rpow_rpow_inv h1.le hK.ne']
  · rw [← e']
    exact (by simpa using (s.equations (mem_Ioi.mpr ht)).1.symm)

theorem radiation : exponent (1/3) = 1/2 := by norm_num [exponent]

theorem dust : exponent 0 = 2/3 := by norm_num [exponent]

theorem critical : exponent (-1/3) = 1 := by norm_num [exponent]

theorem positive_exponent (hw : -1 < w) : 0 < exponent w := by
  rw [exponent_eq]
  exact inv_pos.mpr (index_pos hw)

theorem sublinear (hw : -1 < w) : exponent w < 1 ↔ -1/3 < w := by
  have e : 0 < 3*(1+w) := by linarith
  rw [exponent,div_lt_iff₀ e]
  constructor <;> intro <;> linarith

theorem superlinear (hw : -1 < w) : 1 < exponent w ↔ w < -1/3 := by
  have e : 0 < 3*(1+w) := by linarith
  rw [exponent,lt_div_iff₀ e]
  constructor <;> intro <;> linarith

theorem fluid_solution (hw : -1 < w) {A : ℝ} (hA : 0 < A) :
    let a := fun t : ℝ => A*t^exponent w
    let H := fun t => exponent w / t
    let ρ := fun t => 3*(H t)^2
    BigBang a ∧ Solution (Ioi 0) 0 a H ρ (fun t => w*ρ t) := by
  intro a H ρ
  have he := positive_exponent hw
  have hp (t) (ht : 0 < t) : 0 < a t := mul_pos hA (rpow_pos_of_pos ht _)
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt H (-(exponent w)/t^2) t := by
    simpa [H,Pi.div_def] using! (hasDerivAt_const t (exponent w)).div (hasDerivAt_id' t) ht.ne'
  refine ⟨?_,hp,fun t ht => div_pos he ht,?_,fun t ht => (d t ht).differentiableAt,?_⟩
  · have c := (continuous_rpow_const he.le).continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
    simpa [a,BigBang,zero_rpow he.ne'] using c.tendsto.const_mul A
  · intro t ht
    have t0 : 0 < t := ht
    refine (((hasDerivAt_id' t).rpow_const (p := exponent w) (.inl t0.ne')).const_mul A).congr_deriv ?_
    unfold a H
    rw [rpow_sub_one t0.ne']
    field_simp
  · intro t ht
    have t0 : 0 < t := ht
    apply (components (hp t ht)).mpr
    rw [(d t ht).deriv]
    refine ⟨by simp [ρ],?_⟩
    unfold ρ H exponent
    have h : 0 < 1+w := by linarith
    field_simp
    ring

end
end Theory.FlatExpansion
