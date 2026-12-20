import math.ConicalMetric

/-!
# Three static readings determine a quadratic and predict every fourth reading

The factor of r converting a squared duration to the polynomial is
read from the metric. The argument of the polynomial is r squared.
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open Real

structure Sites where
  a : ℝ
  b : ℝ
  c : ℝ
  first : 0 < a
  middle : a < b
  last : b < c

structure Data where
  a : ℝ
  b : ℝ
  c : ℝ

def triple (R : Sites) (f : ℝ → ℝ) : Data := ⟨f R.a,f R.b,f R.c⟩

def encode (r P : ℝ) := r*(P⁻¹-1)

def slope (r s P Q : ℝ) := (encode s Q - encode r P)/(s^2-r^2)

def leading (R : Sites) (p : Data) :=
  (slope R.b R.c p.b p.c - slope R.a R.b p.a p.b)/(R.c^2-R.a^2)

def middle (R : Sites) (p : Data) :=
  slope R.a R.b p.a p.b - leading R p*(R.a^2+R.b^2)

def trailing (R : Sites) (p : Data) :=
  encode R.a p.a - leading R p*(R.a^2)^2 - middle R p*R.a^2

def model (x y z r : ℝ) := x*(r^2)^2 + y*r^2 + z

def forecast (R : Sites) (p : Data) (r : ℝ) :=
  (1+model (leading R p) (middle R p) (trailing R p) r / r)⁻¹

def Fits (R : Sites) (p : Data) (x y z : ℝ) : Prop :=
  encode R.a p.a = model x y z R.a ∧ encode R.b p.b = model x y z R.b ∧
  encode R.c p.c = model x y z R.c

variable {R : Sites} {p : Data} {x y z : ℝ}

theorem step {a b P Q : ℝ} (u : 0 < a) (v : a < b)
    (g : encode a P = model x y z a) (h : encode b Q = model x y z b) :
    slope a b P Q = x*(a^2+b^2)+y := by
  have w : 0 < b^2-a^2 := by nlinarith
  rw [slope,g,h,div_eq_iff w.ne',model,model]
  ring

theorem coefficients (t : Fits R p x y z) :
    leading R p = x ∧ middle R p = y ∧ trailing R p = z := by
  have h := step R.first R.middle t.1 t.2.1
  have k := step (R.first.trans R.middle) R.last t.2.1 t.2.2
  have a : leading R p = x := by
    have b : 0 < R.c^2-R.a^2 := by nlinarith [R.middle.trans R.last,R.first]
    rw [leading,h,k,div_eq_iff b.ne']
    ring
  have b : middle R p = y := by rw [middle,h,a,add_sub_cancel_left]
  refine ⟨a,b,?_⟩
  rw [trailing,t.1,a,b,model]
  ring

theorem predicts (t : Fits R p x y z) {r P : ℝ}
    (h : encode r P = model x y z r) (hr : 0 < r) : forecast R p r = P := by
  obtain ⟨a,b,c⟩ := coefficients t
  rw [forecast,a,b,c,← h,encode,mul_div_cancel_left₀ _ hr.ne',add_sub_cancel,
    inv_inv]

end
end Theory.ThermalSphere.Clocks
