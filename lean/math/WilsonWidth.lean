import math.WilsonSteps
import math.WilsonTransverse

/-!
# Spatial width of a time increment

At transverse displacement s and time separation r, the fractional
loss is controlled by adjacent axial losses on the scale s²/r.
This comparison involves just the reflected increments of one field.
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonInvariant WilsonAxes WilsonJet WilsonForms WilsonForms.Combo

variable {t i : Index} {F G : V → ℝ} {x : V} {r s b : ℝ}

def forward (t : Index) (F : V → ℝ) (x : V) := F x - F (x + axis t)
def increment (t : Index) (F : V → ℝ) := forward t (forward t F)

theorem forward_mem (p : x ∈ above t) : x + axis t ∈ above t := by
  have a : 0 < x t := p
  simp [above,axis]
  linarith

theorem regular_forward (h : Regular t F) : Regular t (forward t F) :=
  fun x p => (h x p).sub ((h _ (forward_mem p)).comp x (contDiffAt_id.add contDiffAt_const))

theorem forward_deriv (h : Regular t F) (p : x ∈ above t) (i : Index) :
    D i (forward t F) x = forward t (D i F) x := by
  have e := (diff (h _ (forward_mem p))).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).add_const (axis t))
  have u := (diff (h _ p)).hasFDerivAt.sub e
  exact congrArg (fun A : V →L[ℝ] ℝ => A (axis i)) u.fderiv

theorem forward_lap (h : Regular t F) (p : x ∈ above t) :
    L t (forward t F) x = forward t (L t F) x := by
  simp only [forward,L,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have u : D i (forward t F) =ᶠ[𝓝 x] forward t (D i F) :=
    ((up_open t).eventually_mem p).mono fun y b => forward_deriv h b i
  exact (d_same u i).trans (forward_deriv (h.d i) p i)

theorem increment_pos (a : PositiveTime t F) : PositiveTime t (increment t F) := by
  have e := a.pull (fun x : above t => sub (atom x) 1 (atom ⟨_,forward_mem x.property⟩))
  simpa only [left,right,atom_pair,one_mul,map_add,mirror_axis,
    add_right_comm _ (axis t),← add_assoc] using! e

theorem lap_same (e : F =ᶠ[𝓝 x] G) : L t F x = L t G x :=
  Finset.sum_congr rfl fun i _ => d_same
    (e.eventually_nhds.mono fun _ q => d_same q i) i

theorem increment_lap (h : Regular t F) (p : x ∈ above t) :
    L t (increment t F) x = increment t (L t F) x := by
  rw [increment,forward_lap (regular_forward h) p,forward,forward_lap h p,
    forward_lap h (forward_mem p)]
  rfl

theorem increment_lap_two (h : Regular t F) (p : x ∈ above t) :
    L t (L t (increment t F)) x = increment t (L t (L t F)) x := by
  have u : L t (increment t F) =ᶠ[𝓝 x] increment t (L t F) :=
    ((up_open t).eventually_mem p).mono fun _ b => increment_lap h b
  rw [lap_same u,increment_lap h.lap p]

theorem forward_axis (t : Index) (F : V → ℝ) (r : ℝ) :
    forward t F (spine t r) = stepDown (value t F) r := by
  simp only [forward,stepDown,value,spine,add_smul,one_smul]

theorem increment_axis (t : Index) (F : V → ℝ) (r : ℝ) :
    increment t F (spine t r) = change (value t F) r := by
  rw [increment,forward_axis,← step_eq]
  exact congrArg (fun f => stepDown f r) (funext (forward_axis t F))

variable {P : Index → V → ℝ}

theorem transverse_fourth (h : Balance t F P) (p : 0 < r) :
    L t (L t F) (spine t r) = 63/r^2 * (value t (D t (D t F)) r -
      value t (D t F) r / r) := by
  have e : (fun s => s * (L t F (spine t s))) =ᶠ[𝓝 r] fun s => 7 * D t F (spine t s) :=
    (lt_mem_nhds p).mono fun _ b => h.axis_first b
  have a := (hasDerivAt_id' r).mul (spine_deriv h.regular.lap p)
  have j := a.unique (((spine_deriv (h.regular.d t) p).const_mul 7).congr_of_eventuallyEq e)
  unfold value
  field_simp
  linear_combination 9 * r * j + r^2 * h.axis_second p - 9 * h.axis_first p



variable (h : Balance t F P) (a : PositiveTime t F)
  (m : AntitoneOn (value t F) (Ioi 0)) (l : Tendsto (value t F) atTop (𝓝 b))
  (u : ∀ z, 0 < z → b < value t F z)

local notation "A" => system h a m l u

theorem second_system (p : 0 < r) :
    (A).second r = value t (D t (D t F)) r := by
  change value t (box F) r + 7/r * -value t (D t F) r = _
  unfold value
  rw [box_eq t]
  field_simp
  linarith only [h.axis_first p]

theorem second_system_eq (p : 0 < r) :
    value t (L t F) r = -(A).spatialSecond r := by
  change L t F (spine t r) = -(7 / r * -D t F (spine t r))
  field_simp
  linarith only [h.axis_first p]

theorem fourth_system_eq (p : 0 < r) :
    value t (L t (L t F)) r = (A).spatialFourth r := by
  rw [value,transverse_fourth h p,Data.spatialFourth,second_system h a m l u p,
    sub_eq_add_neg,← neg_div]
  rfl

theorem transverse_moments (p : 0 < r) (q : 0 ≤ s) :
    0 ≤ transverse t (increment t F) r s ∧
    transverse t (increment t F) r s ≤ s^2 * change (A).spatialSecond r ∧
    s^2 * change (A).spatialSecond r - s^4 * change (A).spatialFourth r/12 ≤
      transverse t (increment t F) r s := by
  have d := transverse_bounds (regular_forward (regular_forward h.regular))
    (increment_pos a) p q
  change 0 ≤ transverse t (increment t F) r s ∧
    transverse t (increment t F) r s ≤ s^2 * -L t (increment t F) (spine t r) ∧
    s^2 * -L t (increment t F) (spine t r) - s^4 * L t (L t (increment t F)) (spine t r)/12 ≤
      transverse t (increment t F) r s at d
  rw [increment_lap_two h.regular (spine_above t p),increment_lap h.regular (spine_above t p),
    increment_axis,increment_axis] at d
  have q₁ : 0 < r+1 := by positivity
  have q₂ : 0 < r+2 := by positivity
  simp only [change,second_system_eq h a m l u p,second_system_eq h a m l u q₁,
    second_system_eq h a m l u q₂,fourth_system_eq h a m l u p,
    fourth_system_eq h a m l u q₁,fourth_system_eq h a m l u q₂] at d ⊢
  exact ⟨d.1,by linarith only [d.2.1],by linarith only [d.2.2]⟩


/-- Compare spatial displacement at a single separation with a backward
and a forward difference of the axial signal, each two units apart. -/
theorem width_bounds (p : 2 < r) (q : 0 ≤ s) :
    let R := change (A).Y
    let d := s^2/r
    let U := transverse t (increment t F) r s
    0 ≤ U ∧ U ≤ d * (7 * (R (r-2) - R r) + 16/(r+1) * R r) ∧
    d * (7/2 * (R r - R (r+2))) - 12*d^2 * R (r-2) ≤ U := by
  intro R d U
  have v : 0 < r := by linarith
  have w : 0 ≤ d := by unfold d; positivity
  have f := transverse_moments h a m l u v q
  have k := (A).even_spatial v
  have e : s^2 * change (A).spatialSecond r = d * (r * change (A).spatialSecond r) := by
    unfold d
    field_simp
  rw [e] at f
  refine ⟨f.1,f.2.1.trans (mul_le_mul_of_nonneg_left (k.2 p) w),?_⟩
  apply le_trans _ f.2.2
  apply sub_le_sub (mul_le_mul_of_nonneg_left k.1 w)
  have z := ((A).curvature_bounds (sub_pos.mpr p)).1
  rw [sub_add_cancel] at z
  have j := ((A).fourth_change v).trans (mul_le_mul_of_nonneg_left z (by norm_num))
  calc
    _ = d^2 * (r^2 * change (A).spatialFourth r) / 12 := by unfold d; field_simp
    _ ≤ d^2 * (144 * R (r-2)) / 12 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j (sq_nonneg d)) (by norm_num)
    _ = _ := by ring


theorem increment_system (r : ℝ) :
    value t (increment t F) r = change (A).Y r := by
  rw [value,increment_axis]
  simp only [change,system]
  ring


end
end Theory.WilsonLaplace
