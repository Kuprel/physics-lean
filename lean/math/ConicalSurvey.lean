import math.ConicalClock
import math.ConicalInterpolation

/-!
# Recover the unknown duration and radial metric from three probabilities

Identical probes are held at three known radii for a common positive
interval of stationary time. The interval is absent from the record.
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open Real

def rate (L m e r : ℝ) := -interval L m e r (π/2) 1 0 0 0

def signal (L m e t r : ℝ) := returned (t*√(rate L m e r))

def record (R : Sites) (L m e t : ℝ) := triple R (signal L m e t)

def Running (R : Sites) (L m e : ℝ) : Prop :=
  0 < rate L m e R.a ∧ 0 < rate L m e R.b ∧ 0 < rate L m e R.c

def duration (R : Sites) (L : ℝ) (p : Data) := √(L^2 * leading R p)
def parameter (R : Sites) (L : ℝ) (p : Data) := -middle R p / (L^2 * leading R p)
def electricSq (R : Sites) (L : ℝ) (p : Data) := trailing R p / (L^2 * leading R p)

variable {R : Sites} {L m e t r : ℝ}

theorem stationary (L m e r : ℝ) : rate L m e r = r*lapse L m e r := by
  rw [rate,line]
  ring

theorem local_time (t : ℝ) (p : 0 < rate L m e r) :
    (signal L m e t r)⁻¹-1 = t^2 * rate L m e r := by
  rw [signal,recover,mul_pow,sq_sqrt p.le]

theorem local_model (t : ℝ) (hr : 0 < r) (p : 0 < rate L m e r) :
    encode r (signal L m e t r) = model (t^2/L^2) (-(t^2*m)) (t^2*e^2) r := by
  rw [encode,local_time t p,stationary,lapse,profile,model]
  field_simp
  ring

theorem three (h : Running R L m e) (t : ℝ) :
    Fits R (record R L m e t) (t^2/L^2) (-(t^2*m)) (t^2*e^2) :=
  ⟨local_model t R.first h.1,local_model t (R.first.trans R.middle) h.2.1,
    local_model t ((R.first.trans R.middle).trans R.last) h.2.2⟩

theorem fourth (h : Running R L m e) (t : ℝ) (hr : 0 < r) (p : 0 < rate L m e r) :
    forecast R (record R L m e t) r = signal L m e t r :=
  predicts (three h t) (local_model t hr p) hr

theorem decode (hL : 0 < L) (h : Running R L m e) (ht : 0 < t) :
    let p := record R L m e t
    duration R L p = t ∧ parameter R L p = m ∧ electricSq R L p = e^2 := by
  intro p
  have x := coefficients (three h t)
  unfold p
  rw [duration,parameter,electricSq,x.1,x.2.1,x.2.2,mul_div_cancel₀ _
    (by positivity : L^2 ≠ 0),sqrt_sq ht.le,neg_neg]
  constructor
  · rfl
  constructor <;> field_simp

theorem ambiguity {M E s : ℝ} (hL : 0 < L) (h : Running R L m e) (v : Running R L M E)
    (ht : 0 < t) (hs : 0 < s) :
    record R L m e t = record R L M E s ↔ t = s ∧ m = M ∧ e^2 = E^2 := by
  constructor
  · intro w
    have a := decode hL h ht
    dsimp only at a
    rw [w] at a
    have b := decode hL v hs
    exact ⟨a.1.symm.trans b.1,a.2.1.symm.trans b.2.1,a.2.2.symm.trans b.2.2⟩
  rintro ⟨rfl,rfl,w⟩
  simp only [record,triple,signal,stationary,lapse,profile,mul_pow,w]

theorem compatible {M E : ℝ} (hL : 0 < L) (h : Running R L m e) (ht : 0 < t) :
    (Running R L M E ∧ ∃ s > 0, record R L M E s = record R L m e t) ↔
      M = m ∧ E^2 = e^2 := by
  constructor
  · rintro ⟨v,s,hs,w⟩
    exact ((ambiguity hL v h hs ht).mp w).2
  rintro ⟨rfl,b⟩
  have w : rate L M E = rate L M e := by
    ext r
    rw [stationary,stationary,lapse,lapse,profile,profile,mul_pow,mul_pow e,b]
  have v : Running R L M E := by rw [Running,w]; exact h
  exact ⟨v,t,ht,(ambiguity hL v h ht ht).mpr ⟨rfl,rfl,b⟩⟩

end
end Theory.ThermalSphere.Clocks
