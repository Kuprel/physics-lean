import math.EinsteinJetSymmetry

/-!
# The converse to the four-dimensional normal-frame classification

For each pair (a,b) construct a witness to every condition in Natural.
Only the restriction to normal Taylor data is classified. Its smooth
extension used here reads the second derivative slot, as is sufficient
at normal data and along their specified Taylor curves.
-/
namespace Theory.Lovelock
noncomputable section

def model (a b : ℝ) (d : Data) : Tensor := a • frameMetric + b • response d.2.2

theorem model_apply (a b : ℝ) (d : Data) (x y : V) :
    model a b d x y = a * innerM x y + b * response d.2.2 x y := by
  simp [model,frameMetric_apply]

theorem model_rate (a b : ℝ) (q : Jet) (r : Idx → Jet) (i : Idx) (x y : V) :
    deriv (fun t => model a b (taylor q r i t) x y) 0 = b * response (r i) x y := by
  have h : HasDerivAt (fun t : ℝ => a * innerM x y +
      b * (response q x y + t * response (r i) x y)) (b * response (r i) x y) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (response (r i) x y)).const_add
      (response q x y)).const_mul b).const_add (a * innerM x y)
  simp only [model_apply,taylor,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  exact h.deriv

def canonical (a b : ℝ) : Natural where
  value := model a b
  smooth q := by unfold model; fun_prop
  symmetric q x y := by rw [model_apply,model_apply,inner_comm x y,response_symm _ x y]
  coordinate q p L h C hc e x y := by
    rw [model_apply,model_apply,h]
    exact congrArg (fun t => a * innerM x y + b * t) (response_coordinate q p L h C hc e x y)
  divergence q r hr x := by
    simp only [model_rate,← Finset.mul_sum,response_conserved r hr,mul_zero]

namespace Natural

def components (T : Natural) (q : Jet) : Matrix4 :=
  fun j l => sign j * sign l * T.value (normal q) (axis j) (axis l)

theorem canonical_components (a b : ℝ) (q : Jet) (j l : Idx) :
    (canonical a b).components q j l = a * eta j l + b * einstein q j l := by
  change sign j * sign l * model a b (normal q) (axis j) (axis l) = _
  rw [model_apply,inner_axis]
  have e : sign j * sign l * (sign j * sign l) = 1 := by
    rw [mul_mul_mul_comm,sign_sq,sign_sq,one_mul]
  simp only [normal,response_axes]
  rw [mul_add,mul_left_comm _ a,lower_eta,mul_left_comm _ b,
    ← mul_assoc (sign j * sign l) (sign j * sign l),e,one_mul]

/-- A classification of functions on the entire space of normal
jets. The quantified witness on the left includes all smoothness,
frame invariance, cubic invariance, symmetry and divergence conditions. -/
theorem realized_iff (F : Jet → Matrix4) :
    (∃ T : Natural, F = T.components) ↔
    ∃! c : ℝ × ℝ, ∀ q i j, F q i j = c.1 * eta i j + c.2 * einstein q i j := by
  constructor
  · rintro ⟨T,rfl⟩
    exact T.lovelock
  · rintro ⟨⟨a,b⟩,h,_⟩
    exact ⟨canonical a b,funext fun q => funext fun i => funext fun j =>
      (h q i j).trans (canonical_components a b q i j).symm⟩

theorem full_range (a b : ℝ) :
    ∃ T : Natural, ∀ q i j, T.components q i j = a * eta i j + b * einstein q i j :=
  ⟨canonical a b,canonical_components a b⟩

end Natural
end
end Theory.Lovelock
