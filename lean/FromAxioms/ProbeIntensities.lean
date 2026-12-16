import FromAxioms.MatterCalibration
import FromAxioms.PolarizationRates

/-! # Both individual polarization shifts on the magnetic torus

The contrast cancels an arbitrary coherent offset. To control each
intensity separately we bound the total unshifted amplitude, which
can be done by bounding the unshifted intensity alone.
-/
namespace FromAxioms.ProbeIntensities
noncomputable section
open PolarizationRates Charges ChargeTests Filter Topology HigherSpin

def baseline (A : ArrayProbe) (l : List Kind) (u : ℝ) (n : ℕ) :=
  let D := A.detector n
  soft 1 (charge A l u n) D.p D.q D.e + A.offset n

def Bounded (A : ArrayProbe) (l : List Kind) (u : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n, intensity (A.detector n) (charge A l u n) (A.offset n) 0 ≤ C

theorem shift (A : ArrayProbe) (l : List Kind) (u : ℝ) (n : ℕ) (c : ℂ) :
    intensity (A.detector n) (charge A l u n) (A.offset n) c =
      ‖baseline A l u n + c * ∑ i, charge A l u n i‖^2 := by
  rw [intensity,shifted,baseline]
  congr 2
  abel

theorem individual (A : ArrayProbe) (l : List Kind) (u : ℝ)
    (bound : Bounded A l u) (contrast : flat A l u) : unchanged A l u := by
  obtain ⟨C,hC⟩ := bound
  have bounded (n : ℕ) : ‖baseline A l u n‖ ≤ Real.sqrt C := by
    have h := hC n
    rw [shift,zero_mul,add_zero] at h
    exact Real.le_sqrt_of_sq_le h
  have cancel := limit A l u
  rw [(flat_iff A l u).mp contrast,Complex.ofReal_zero] at cancel
  intro c _
  simpa only [shift,zero_mul,add_zero] using
    MatterCalibration.intensity _ _ bounded cancel c

theorem both_iff (A B : ArrayProbe) {m : ℕ} (hm : 0 < m) (q r : ℝ)
    (left : Bounded A (copies m (family q r)) 0)
    (right : Bounded B (copies m (family q r)) 1) :
    unchanged A (copies m (family q r)) 0 ∧ unchanged B (copies m (family q r)) 1 ↔
      q = 2/3 ∧ r = -1 := by
  constructor
  · rintro ⟨a,b⟩
    exact (charges A B hm a b).2
  · intro h
    obtain ⟨a,b⟩ := (family_iff A B hm q r).mpr ((charges_forced q r).mpr h)
    exact ⟨individual A _ _ left a,individual B _ _ right b⟩

end
end FromAxioms.ProbeIntensities
