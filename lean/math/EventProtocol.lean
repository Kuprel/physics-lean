import math.EventObservations

/-!
# Distinguishing two input labels with several probes

Row and column factors can include a change of phase. The determinant
test also works for zero entries. Dividing by two entries only gives a
test on their nonzero locus.
-/
namespace Theory.EventGeometry.Protocol
noncomputable section
set_option autoImplicit false

variable {E I 𝕜 : Type*} [Field 𝕜] (A : E → I → 𝕜)

def minor (x y : E) (i j : I) := A x i * A y j - A x j * A y i

def Blind := ∀ x y i j, minor A x y i j = 0

def cross (x y : E) (i j : I) := (A x i * A y j) / (A x j * A y i)

def gain (r : E → 𝕜) (c : I → 𝕜) (x : E) (i : I) := r x * A x i * c i

theorem minor_gain (r : E → 𝕜) (c : I → 𝕜) (x y : E) (i j : I) :
    minor (gain A r c) x y i j = r x * r y * c i * c j * minor A x y i j := by
  unfold minor gain
  ring

theorem cross_gain (r : E → 𝕜) (c : I → 𝕜) (hr : ∀ x, r x ≠ 0) (hc : ∀ i, c i ≠ 0)
    (x y : E) (i j : I) : cross (gain A r c) x y i j = cross A x y i j := by
  let s := r x * r y * c i * c j
  have ns : s ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hr _) (hr _)) (hc _)) (hc _)
  have h (u v : I) : gain A r c x u * gain A r c y v =
      r x * r y * c u * c v * (A x u * A y v) := by unfold gain; ring
  rw [cross,h,h,mul_right_comm (r x * r y) (c j) (c i),mul_div_mul_left _ _ ns]
  rfl

theorem cross_eq_one {x y : E} {i j : I} (hx : A x j ≠ 0) (hy : A y i ≠ 0) :
    cross A x y i j = 1 ↔ minor A x y i j = 0 := by
  rw [cross,div_eq_iff (mul_ne_zero hx hy),one_mul,minor,sub_eq_zero]

variable {A}

theorem of_factors (r : E → 𝕜) (c : I → 𝕜) (h : ∀ x i, A x i = r x * c i) :
    Blind A := by
  intro x y i j
  simp only [minor,h]
  ring

theorem Blind.pivot (h : Blind A) {y : E} {j : I} (p : A y j ≠ 0) (x : E) (i : I) :
    A x i = A x j / A y j * A y i := by
  rw [div_mul_eq_mul_div,eq_div_iff p]
  exact sub_eq_zero.mp (h x y i j)

theorem blind_iff : Blind A ↔ ∃ (r : E → 𝕜) (c : I → 𝕜), ∀ x i, A x i = r x * c i := by
  constructor
  · intro h
    by_cases z : ∀ x i, A x i = 0
    · exact ⟨fun _ => 0,fun _ => 0,fun x i => by simp [z]⟩
    push Not at z
    obtain ⟨y,j,p⟩ := z
    exact ⟨fun x => A x j / A y j,A y,h.pivot p⟩
  · rintro ⟨r,c,h⟩
    exact of_factors r c h

theorem Blind.power {B : E → I → ℂ} (h : Blind B) :
    Blind (fun x i => ‖B x i‖^2) := by
  obtain ⟨r,c,b⟩ := blind_iff.mp h
  exact of_factors (fun x => ‖r x‖^2) (fun i => ‖c i‖^2)
    fun x i => by rw [b,norm_mul,mul_pow]

theorem Blind.collapse {P : E → I → ℝ} (h : Blind P) (f : E → I)
    (valid : Valid (fun x y => P x (f y))) :
    contrast (fun x y => P x (f y)) = 0 := by
  funext x y
  have hn := mul_ne_zero (valid x y).1.ne' (valid y x).1.ne'
  rw [ratio _ valid,sub_eq_zero.mp (h x y (f x) (f y)),div_self hn,Real.log_one,zero_div]
  rfl

end
end Theory.EventGeometry.Protocol
