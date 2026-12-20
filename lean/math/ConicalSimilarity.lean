import math.ConicalClockArea

/-!
# A scale ambiguity when the radial calibration is withheld

Enlarge every coordinate radius and shorten the recording time.
The same probabilities can come from a larger horizon.
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open Real

def enlarge (R : Sites) (s : ℝ) (hs : 0 < s) : Sites :=
  ⟨s*R.a,s*R.b,s*R.c,mul_pos hs R.first,mul_lt_mul_of_pos_left R.middle hs,
    mul_lt_mul_of_pos_left R.last hs⟩

variable {s L E F : ℝ} {n : ℕ}

theorem scale_rate (hs : 0 < s) (L m e r : ℝ) :
    rate L (s^2*m) (s^2*e) (s*r) = s^3 * rate L m e r := by
  rw [stationary,stationary,lapse,lapse,profile,profile,mul_inv_rev]
  field_simp

theorem scale_signal (hs : 0 < s) (L m e t r : ℝ) :
    signal L (s^2*m) (s^2*e) (t/√(s^3)) (s*r) = signal L m e t r := by
  rw [signal,signal,scale_rate hs,sqrt_mul (by positivity : 0 ≤ s^3),
    ← mul_assoc,div_mul_cancel₀ _ (by positivity : √(s^3) ≠ 0)]

theorem scale_survey (hs : 0 < s) (R : Sites) (n : ℕ) (L E F t : ℝ) :
    survey (enlarge R s hs) n L (s^2*E) (s^2*F) (t/√(s^3)) = survey R n L E F t := by
  have m : massDatum n (s^2*E) (s^2*F) = s^2 * massDatum n E F := by
    unfold massDatum
    ring
  have d : fluxDatum n L (s^2*E) (s^2*F) = s^2 * fluxDatum n L E F := by
    unfold fluxDatum
    ring
  simp only [survey,record,triple,enlarge,m,d,scale_signal hs]

theorem scale_outer (hs : 0 < s) (n : ℕ) (L E F : ℝ) :
    outer n L (s^2*E) (s^2*F) = s * outer n L E F := by
  have a (x : ℝ) : chiral n (s^2*x) = s*chiral n x := by
    rw [chiral,chiral,show 12*(s^2*x)/n = s^2*(12*x/n) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  rw [outer,outer,a,a]
  ring

theorem scale_area (hs : 0 < s) (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F) :
    horizonArea n L (s^2*E) (s^2*F) = s*horizonArea n L E F := by
  have x : 0 < outer n L E F := (abs_nonneg _).trans_lt (separated hn hL he hf)
  rw [horizonArea,horizonArea,scale_outer hs,surface hL (mul_pos hs x),surface hL x]
  ring

theorem same_probabilities (hs : 0 < s) (hn : 0 < n) (hL : 0 < L) (he : 0 < E)
    (hf : 0 < F) (R : Sites) (hr : outer n L E F < R.a) (t : ℝ) (ht : 0 < t) :
    let p := survey R n L E F t
    inferredArea (enlarge R s hs) L p = s*inferredArea R L p := by
  intro p
  have r : outer n L (s^2*E) (s^2*F) < (enlarge R s hs).a := by
    rw [scale_outer hs]
    exact mul_lt_mul_of_pos_left hr hs
  have b := read_area hn hL (by positivity : 0 < s^2*E) (by positivity : 0 < s^2*F)
    r (by positivity : 0 < t/√(s^3))
  rw [scale_survey hs,scale_area hs hn hL he hf] at b
  rw [b,read_area hn hL he hf hr ht]

end
end Theory.ThermalSphere.Clocks
