import math.ConicalSurvey
import math.ConicalDegeneracy

/-!
# An escape threshold inferred from a finite list of probabilities
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open Real

def radius (L m d : ℝ) := √((L^2*m+√((L^2*m)^2-4*L^2*d))/2)
def inferred (R : Sites) (L : ℝ) (p : Data) :=
  radius L (parameter R L p) (electricSq R L p)
def inferredArea (R : Sites) (L : ℝ) (p : Data) := 4*π*sectionScale L*inferred R L p

def survey (R : Sites) (n : ℕ) (L E F t : ℝ) :=
  record R L (massDatum n E F) (fluxDatum n L E F) t

variable {n : ℕ} {R : Sites} {L E F t r p q : ℝ}

theorem radius_eq (hL : 0 < L) (h : |q| ≤ p) :
    radius L (ThermalSphere.parameter L p q) ((momentum L p q)^2) = p := by
  have hp : 0 ≤ p := (abs_nonneg _).trans h
  have d : 0 ≤ p^2-q^2 := by
    rw [← sq_abs q]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg q) h 2)
  rw [radius,ThermalSphere.parameter,momentum,mul_div_cancel₀ _ (by positivity : L^2 ≠ 0),
    show (p^2+q^2)^2-4*L^2*(p*q/L)^2 = (p^2-q^2)^2 by field_simp; ring,
    sqrt_sq d,show (p^2+q^2+(p^2-q^2))/2 = p^2 by ring,sqrt_sq hp]

theorem runs (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < r) : 0 < rate L (massDatum n E F) (fluxDatum n L E F) r := by
  have a := (roots hn hL he hf).lapse_pos hL one_pos hr
  rw [stationary]
  refine mul_pos ((abs_nonneg _).trans_lt ((separated hn hL he hf).trans hr)) ?_
  rwa [← dictionary _ _ _ _ _,show 8*1*(massDatum n E F/8) = massDatum n E F by ring,
    show 4*1*(fluxDatum n L E F/4) = fluxDatum n L E F by ring] at a

theorem exterior (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) : Running R L (massDatum n E F) (fluxDatum n L E F) :=
  ⟨runs hn hL he hf hr,runs hn hL he hf (hr.trans R.middle),
    runs hn hL he hf ((hr.trans R.middle).trans R.last)⟩

theorem boundary (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) (ht : 0 < t) :
    inferred R L (survey R n L E F t) = outer n L E F := by
  have a := decode hL (exterior hn hL he hf hr) ht
  have b := data_eq hn hL he hf
  rw [inferred,survey,a.2.1,a.2.2,← b.1,← b.2,radius_eq hL (separated hn hL he hf).le]

theorem read_area (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) (ht : 0 < t) :
    inferredArea R L (survey R n L E F t) = horizonArea n L E F := by
  rw [inferredArea,boundary hn hL he hf hr ht,horizonArea,
    surface hL ((abs_nonneg _).trans_lt (separated hn hL he hf))]

theorem escape_from_record (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) (ht : 0 < t) (y : ℝ) :
    Escapes L (massDatum n E F) (fluxDatum n L E F) y ↔
      inferred R L (survey R n L E F t) < y := by
  rw [horizon hn hL he hf,boundary hn hL he hf hr ht]

end
end Theory.ThermalSphere.Clocks
