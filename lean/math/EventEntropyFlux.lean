import math.EventEntropyBalance
import math.HawkingFlux

/-!
# A conditional count theorem from the Schwarzschild packet spectrum

For each energy gap take a late-time occupation and divide by
the transmitted fraction of that channel. Its equality with the
unit-normalized creation strength is a conclusion of the wave
calculation. The comparison with the finite-sector process below
remains an extra hypothesis.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

open HawkingFlux RindlerMixing

variable {G M ω : ℝ}

def production (G M ω : ℝ) := β (freq G M ω)^2

theorem strength (g : 0 < G) (m : 0 < M) (w : 0 < ω) :
    production G M ω = 1/(exp (8*π*G*M*ω)-1) := by
  have e : 0 < freq G M ω := by unfold freq; positivity
  rw [production,creation e]
  rw [show 2*π*freq G M ω = 8*π*G*M*ω by unfold freq; ring]

def reading {l : ℕ} (C : Channel G M ω l) (K : Regular) (a b c : ℝ → ℂ) :=
  limUnder atTop (C.occupationAt K a b c) / C.Γ

theorem transmitted {l : ℕ} (C : Channel G M ω l) (K : Regular) (a b c : ℝ → ℂ)
    (g : 0 < G) (m : 0 < M) (w : 0 < ω) (p : 0 < C.Γ) :
    reading C K a b c = production G M ω := by
  rw [reading,(C.hawking K g m w a b c).1.limUnder_eq,strength g m w,
    div_right_comm,div_self p.ne']

namespace Ladder
variable (L : Ladder G)

def light (n : ℕ) := production G (L.mass (n+1)) (L.gap n)

theorem spectrum : States.Thermal L L.light :=
  fun n => strength L.gravity (L.pos (n+1)) (L.gap_pos n)

structure Packet (n : ℕ) where
  order : ℕ
  channel : Channel G (L.mass (n+1)) (L.gap n) order
  nonzero : 0 < channel.Γ
  regular : Regular
  a : ℝ → ℂ
  b : ℝ → ℂ
  c : ℝ → ℂ

def record (f : ∀ n, L.Packet n) (n : ℕ) :=
  reading (f n).channel (f n).regular (f n).a (f n).b (f n).c

theorem packet (f : ∀ n, L.Packet n) : L.record f = L.light := by
  funext n
  exact transmitted _ _ _ _ _ L.gravity (L.pos _) (L.gap_pos n) (f n).nonzero

theorem from_flux (f : ∀ n, L.Packet n) (S : States)
    (match_rates : S.Agrees (L.record f)) :
    Tendsto (fun n => log (S.count n)/(L.area n/G)) atTop (𝓝 (1/4)) := by
  rw [L.packet f] at match_rates
  exact S.quarter L match_rates L.spectrum

end Ladder

end
end Theory.EventGeometry.Entropy
