import math.ConicalClockArea

/-!
# Exactly which quantum states can reproduce the three clock readings?

The comparison state may use any positive duration. No energies,
electric measurement, horizon or time label enter the set definition.
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open ThermalCircle (System plus minus)
open Set

def possible (R : Sites) (n : ℕ) (L : ℝ) (p : Data) : Set (System n) :=
  {u | Running R L (massDatum n (plus n u) (minus n u))
          (fluxDatum n L (plus n u) (minus n u)) ∧
       ∃ t > 0, survey R n L (plus n u) (minus n u) t = p}

variable {R : Sites} {n : ℕ} {L E F t A B : ℝ}

theorem two_solutions (hn : 0 < n) (hL : 0 < L) :
    (massDatum n A B = massDatum n E F ∧
      (fluxDatum n L A B)^2 = (fluxDatum n L E F)^2) ↔
      (A = E ∧ B = F) ∨ (A = F ∧ B = E) := by
  have p : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨a,b⟩
    rw [massDatum,massDatum,div_left_inj' p] at a
    rw [fluxDatum,fluxDatum,sq_eq_sq_iff_eq_or_eq_neg,← neg_div,
      div_left_inj' p,div_left_inj' p,← mul_neg] at b
    rcases b with c|c
    · have d := mul_left_cancel₀ (by positivity : 12*L ≠ 0) c
      left
      constructor <;> linarith
    have d := mul_left_cancel₀ (by positivity : 12*L ≠ 0) c
    right
    constructor <;> linarith
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨rfl,rfl⟩
  obtain ⟨_,_,m,e⟩ := signs n L B A
  rw [m,e,neg_sq]
  exact ⟨rfl,rfl⟩

theorem states_of_record (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) (ht : 0 < t) :
    possible R n L (survey R n L E F t) = states n L E F ∪ states n L F E := by
  ext u
  rw [mem_union,states_iff hn hL,states_iff hn hL,← two_solutions hn hL]
  exact compatible hL (exterior hn hL he hf hr) ht

theorem identifies (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) (ht : 0 < t) (u : System n) :
    u ∈ possible R n L (survey R n L E F t) ↔
      (plus n u = E ∧ minus n u = F) ∨ (plus n u = F ∧ minus n u = E) := by
  rw [states_of_record hn hL he hf hr ht,mem_union,states_iff hn hL,states_iff hn hL]

theorem common_area (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) (ht : 0 < t) (u : System n)
    (h : u ∈ possible R n L (survey R n L E F t)) :
    horizonArea n L (plus n u) (minus n u) = inferredArea R L (survey R n L E F t) := by
  rw [read_area hn hL he hf hr ht]
  rcases (identifies hn hL he hf hr ht u).mp h with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  have x := (abs_nonneg _).trans_lt (separated hn hL he hf)
  rw [a,b,horizonArea,horizonArea,(signs n L E F).1,surface hL x,surface hL x]

end
end Theory.ThermalSphere.Clocks
