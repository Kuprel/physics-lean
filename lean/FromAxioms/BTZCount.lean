import FromAxioms.CardyCount
import FromAxioms.PhysicalInputs

/-!
# Comparing the two-sector window count with the BTZ horizon

The input is a modular cylinder spectrum at the Brown–Henneaux charge.
The count and its error are computed from that spectrum. Both angular
momentum signs are allowed. The two-sector high-energy hypothesis
excludes the extremal endpoint.
-/

namespace FromAxioms.BTZCount
noncomputable section
open ModularSpectrum CardyCount Holography Real Filter Topology

def plus (L G p q : ℝ) := (BTZ.mass L G p q * L + BTZ.spin L G p q)/2
def minus (L G p q : ℝ) := (BTZ.mass L G p q * L - BTZ.spin L G p q)/2

variable {ι : Type*} {L G p q : ℝ} (S : Spectrum ι (brownHenneaux L G))

def states (p q : ℝ) := count S (plus L G p q) (minus L G p q)
def remainder (p q : ℝ) := error S (plus L G p q) (minus L G p q)

theorem estimate (h : Large S (plus L G p q) (minus L G p q)) :
    0 < states S p q ∧
    PhysicalInputs.CardyEstimate (log (states S p q : ℝ)) (remainder S p q) L G p q :=
  (cardy S h).2

theorem horizon (hL : 0 < L) (hG : 0 < G) (hq : |q| ≤ p)
    (h : Large S (plus L G p q) (minus L G p q)) :
    |log (states S p q : ℝ) - BTZ.entropy G p| ≤ remainder S p q :=
  PhysicalInputs.entropy_of_count _ _ _ _ _ _ (estimate S h).2 hL hG hq

theorem nonextremal (hL : 0 < L) (hG : 0 < G)
    (h : Large S (plus L G p q) (minus L G p q)) : p ≠ |q| := by
  obtain ⟨a,b,_⟩ := h
  obtain ⟨u,v⟩ := BTZ.chiral_energies hL hG p q
  rw [plus,u] at a
  rw [minus,v] at b
  intro e
  rcases le_total 0 q with hq|hq
  · rw [e,abs_of_nonneg hq,sub_self] at b
    simp at b
  · rw [e,abs_of_nonpos hq,neg_add_cancel] at a
    simp at a

theorem asymptotic {α : Type*} {l : Filter α} {P Q : α → ℝ}
    (hL : 0 < L) (hG : 0 < G) (hq : ∀ᶠ n in l, |Q n| ≤ P n)
    (hp : Tendsto (fun n => plus L G (P n) (Q n)) l atTop)
    (hm : Tendsto (fun n => minus L G (P n) (Q n)) l atTop) :
    Tendsto (fun n => log (states S (P n) (Q n) : ℝ) / BTZ.entropy G (P n)) l (𝓝 1) := by
  apply (CardyCount.asymptotic S hp hm).2.congr'
  filter_upwards [hq] with n hn
  rw [states,plus,minus,BTZ.rotating_cardy hL hG hn]

end
end FromAxioms.BTZCount
