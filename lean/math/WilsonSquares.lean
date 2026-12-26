import math.WilsonTwist
import math.WilsonSlip

/-!
# Plaquettes of the three families of lines

The lines of type a, the lines `frame a` and the symmetric lines have almost the same plaquettes. In a
plane which contains the axis a, the plaquettes of `frame a` are small, since the lines in two slices
differ little. So the plaquettes of all families are small (`hub_square`, `type_square`).
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonMesh Theory.WilsonFat Theory.WilsonTwist Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The distance from 1 of a plaquette of lines g of length ℓ. -/
def square (ℓ : ℤ) (g : Axis → (Axis → ℤ) → Uni N) (X : Axis → ℤ) (c c' : Axis) : ℝ :=
  ‖((g c X * g c' (X + ℓ • unit c) : Uni N) : Matrix N N ℂ) -
    (g c' X * g c (X + ℓ • unit c') : Uni N)‖

/-- The difference of a line of type a and the line at the height s, carried back by the poles. -/
def drag (a c : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) (s : ℤ) : ℝ :=
  ‖(cord (others a) m j y X c : Matrix N N ℂ) - (poles a m j y X s *
    cord (others a) m j y (X + s • unit a) c * (poles a m j y (X + wide m ^ j • unit c) s)⁻¹ : Uni N)‖

theorem bend_square (A : Finset Axis) (m j : ℕ) (y : Cell → Uni N) (v : Axis → ℤ) (c c' : Axis) :
    bend (knits A m j y) v c c' =
      square (wide m ^ j) (fun c X => cord A m j y X c) (wide m ^ j • v) c c' := by
  have k (w : Axis → ℤ) (c : Axis) : knits A m j y (w,c) = cord A m j y (wide m ^ j • w) c := by
    have := knits_cord A m j y 0 c w
    rwa [shift_zero,zero_add] at this
  rw [bend,k,k,k,k,square,smul_add,smul_add]

variable {ℓ : ℤ} {g g' : Axis → (Axis → ℤ) → Uni N} {X : Axis → ℤ} {c c' : Axis}

theorem square_change : square ℓ g X c c' ≤ square ℓ g' X c c' +
    (‖(g c X : Matrix N N ℂ) - (g' c X : Matrix N N ℂ)‖ +
      ‖(g c' (X + ℓ • unit c) : Matrix N N ℂ) - (g' c' (X + ℓ • unit c) : Matrix N N ℂ)‖ +
      (‖(g c' X : Matrix N N ℂ) - (g' c' X : Matrix N N ℂ)‖ +
        ‖(g c (X + ℓ • unit c') : Matrix N N ℂ) - (g' c (X + ℓ • unit c') : Matrix N N ℂ)‖)) := by
  have a := norm_mul_sub_mul (g c X) (g c' (X + ℓ • unit c)) (g' c X) (g' c' (X + ℓ • unit c))
  have b := norm_mul_sub_mul (g' c' X) (g' c (X + ℓ • unit c')) (g c' X) (g c (X + ℓ • unit c'))
  rw [norm_sub_rev (g' c' X : Matrix N N ℂ),norm_sub_rev (g' c (X + ℓ • unit c') : Matrix N N ℂ)] at b
  have t := dist_tri (g c X * g c' (X + ℓ • unit c)) (g' c X * g' c' (X + ℓ • unit c))
    (g c' X * g c (X + ℓ • unit c'))
  have t' := dist_tri (g' c X * g' c' (X + ℓ • unit c)) (g' c' X * g' c (X + ℓ • unit c'))
    (g c' X * g c (X + ℓ • unit c'))
  unfold square
  linarith only [a,b,t,t']

theorem square_gauge (h : (Axis → ℤ) → Uni N) :
    square ℓ (fun c Y => (h Y)⁻¹ * g c Y * h (Y + ℓ • unit c)) X c c' = square ℓ g X c c' := by
  have e : X + ℓ • unit c' + ℓ • unit c = X + ℓ • unit c + ℓ • unit c' := by abel
  have a : (h X)⁻¹ * g c X * h (X + ℓ • unit c) * ((h (X + ℓ • unit c))⁻¹ * g c' (X + ℓ • unit c) *
      h (X + ℓ • unit c + ℓ • unit c')) =
      (h X)⁻¹ * (g c X * g c' (X + ℓ • unit c)) * h (X + ℓ • unit c + ℓ • unit c') := by group
  have b : (h X)⁻¹ * g c' X * h (X + ℓ • unit c') * ((h (X + ℓ • unit c'))⁻¹ *
      g c (X + ℓ • unit c') * h (X + ℓ • unit c' + ℓ • unit c)) =
      (h X)⁻¹ * (g c' X * g c (X + ℓ • unit c')) * h (X + ℓ • unit c + ℓ • unit c') := by
    rw [e]
    group
  simp only [square]
  rw [a,b,WilsonBend.dist_mul_right,WilsonBend.dist_mul_left]

variable {a : Axis} {m j : ℕ} {y : Cell → Uni N}

/-- The lines `frame a` are averages of lines of type a. -/
theorem frame_cord (hc : c ≠ a) : ‖(frame a m j y X c : Matrix N N ℂ) -
    (cord (others a) m j y X c : Matrix N N ℂ)‖ ≤ 𝔼 s ∈ stretch m j, drag a c m j y X s := by
  have n := norm_mid_sub (s := stretch m j) (o := 0) (u := fun s => poles a m j y X s *
    cord (others a) m j y (X + s • unit a) c * (poles a m j y (X + wide m ^ j • unit c) s)⁻¹)
  have z : poles a m j y X 0 * cord (others a) m j y (X + (0:ℤ) • unit a) c *
      (poles a m j y (X + wide m ^ j • unit c) 0)⁻¹ = cord (others a) m j y X c := by
    rw [poles_zero,poles_zero,zero_smul,add_zero,one_mul,inv_one,mul_one]
  simp only [z] at n
  rw [frame,ite_eq_right hc]
  refine n.trans (le_of_eq (expect_congr rfl fun s _ => ?_))
  rw [norm_sub_rev,drag]

/-- The plaquettes of `frame a` in the planes which contain the axis a. -/
theorem frame_plane : square (wide m ^ j) (fun c X => frame a m j y X c) X a c ≤
    drag a c m j y X (wide m ^ j) + (‖(frame a m j y (X + wide m ^ j • unit a) c : Matrix N N ℂ) -
      (cord (others a) m j y (X + wide m ^ j • unit a) c : Matrix N N ℂ)‖ +
        ‖(frame a m j y X c : Matrix N N ℂ) - (cord (others a) m j y X c : Matrix N N ℂ)‖) := by
  let ℓ := wide m ^ j
  let p := poles a m j y X ℓ
  let p' := poles a m j y (X + ℓ • unit c) ℓ
  let F := frame a m j y X c
  let F' := frame a m j y (X + ℓ • unit a) c
  let K := cord (others a) m j y X c
  let K' := cord (others a) m j y (X + ℓ • unit a) c
  have e (Y : Axis → ℤ) : frame a m j y Y a = poles a m j y Y ℓ := ite_eq_left rfl
  have t1 := dist_tri (p * F') (p * K') (F * p')
  have t2 := dist_tri (p * K') (K * p') (F * p')
  have d1 : ‖((p * F' : Uni N) : Matrix N N ℂ) - (p * K' : Uni N)‖ =
      ‖(F' : Matrix N N ℂ) - (K' : Matrix N N ℂ)‖ := WilsonBend.dist_mul_left _ _ _
  have d2 : ‖((K * p' : Uni N) : Matrix N N ℂ) - (F * p' : Uni N)‖ =
      ‖(F : Matrix N N ℂ) - (K : Matrix N N ℂ)‖ := by
    rw [WilsonBend.dist_mul_right,norm_sub_rev]
  have d3 : ‖((p * K' : Uni N) : Matrix N N ℂ) - (K * p' : Uni N)‖ =
      drag a c m j y X (wide m ^ j) := by
    have := WilsonBend.dist_mul_right p' (p * K' * p'⁻¹) K
    rw [inv_mul_cancel_right] at this
    rw [this,norm_sub_rev]
    rfl
  simp only [square,e]
  change ‖((p * F' : Uni N) : Matrix N N ℂ) - (F * p' : Uni N)‖ ≤ _
  linarith only [t1,t2,d1,d2,d3]

/-! ## The three families -/

theorem square_twist (a : Axis) : square (wide m ^ j) (fun c X => twist a m j c y X) X c c' =
    square (wide m ^ j) (fun c X => frame a m j y X c) X c c' := square_gauge (spin a m j y)

/-- The difference of the two families at one line. -/
def skew (a c : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) : ℝ :=
  ‖(twist a m j c y X : Matrix N N ℂ) - (hub m j c y X : Matrix N N ℂ)‖

/-- The difference of `frame a` and the lines of type a at one line. -/
def smear (a c : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) : ℝ :=
  ‖(frame a m j y X c : Matrix N N ℂ) - (cord (others a) m j y X c : Matrix N N ℂ)‖

/-- The plaquettes of the symmetric lines. -/
theorem hub_square : square (wide m ^ j) (fun c X => hub m j c y X) X c c' ≤
    drag c c' m j y X (wide m ^ j) + (smear c c' m j y (X + wide m ^ j • unit c) + smear c c' m j y X) +
      (skew c c m j y X + skew c c' m j y (X + wide m ^ j • unit c) +
        (skew c c' m j y X + skew c c m j y (X + wide m ^ j • unit c'))) := by
  have a := square_change (ℓ := wide m ^ j) (g := fun c X => hub m j c y X)
    (g' := fun e X => twist c m j e y X) (X := X) (c := c) (c' := c')
  rw [square_twist] at a
  have b := frame_plane (a := c) (c := c') (m := m) (j := j) (y := y) (X := X)
  simp only [norm_sub_rev (hub m j _ y _ : Matrix N N ℂ)] at a
  unfold skew smear
  linarith only [a,b]

/-- The plaquettes of the lines of type a. -/
theorem type_square : square (wide m ^ j) (fun c X => cord (others a) m j y X c) X c c' ≤
    square (wide m ^ j) (fun c X => hub m j c y X) X c c' +
      (skew a c m j y X + skew a c' m j y (X + wide m ^ j • unit c) +
        (skew a c' m j y X + skew a c m j y (X + wide m ^ j • unit c'))) +
      (smear a c m j y X + smear a c' m j y (X + wide m ^ j • unit c) +
        (smear a c' m j y X + smear a c m j y (X + wide m ^ j • unit c'))) := by
  have s := square_change (ℓ := wide m ^ j) (g := fun c X => cord (others a) m j y X c)
    (g' := fun c X => frame a m j y X c) (X := X) (c := c) (c' := c')
  have t := square_change (ℓ := wide m ^ j) (g := fun c X => twist a m j c y X)
    (g' := fun c X => hub m j c y X) (X := X) (c := c) (c' := c')
  rw [square_twist] at t
  simp only [norm_sub_rev (cord (others a) m j y _ _ : Matrix N N ℂ)] at s
  unfold skew smear
  linarith only [s,t]

end
end Theory.WilsonSquares
