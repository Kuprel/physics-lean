import math.D3FarField
import math.D3ProbeLimit

/-!
# The normalized transition seen from positive height

This observable uses the particle bulk and the norms of three
independently specified particle states. The fixed-rank far-field
limit equals the normalized matrix three-point function.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator Filter Topology KaluzaKlein Droplet.Multipole
open scoped InnerProductSpace

def scan (N k q : ℕ) (y : ℝ) : ℂ :=
  if h : 0 < N ∧ k ≤ N then
    let : NeZero N := ⟨h.1.ne'⟩
    measured N k q h.2 y /
      ((‖giant N (k-q) (by omega)‖ * ‖giant N k h.2‖ * ‖quantum N q‖ : ℝ) : ℂ)
  else 0

theorem scan_limit (N k q : ℕ) :
    Tendsto (scan N k q) atTop (𝓝 (extremal N k q)) := by
  by_cases h : 0 < N ∧ k ≤ N
  · let : NeZero N := ⟨h.1.ne'⟩
    unfold scan extremal
    simp only [dite_eq_left h,← giant_boundary,← quantum_light,LinearIsometryEquiv.norm_map]
    exact (far_field h.2 q).div_const _
  · unfold scan extremal
    simp only [dite_eq_right h]
    exact tendsto_const_nhds

theorem read_extremal (N k q : ℕ) : limUnder atTop (scan N k q) = extremal N k q :=
  (scan_limit N k q).limUnder_eq

theorem scanned_orbit {k : ℕ → ℕ} {a : ℝ} (h : ∀ᶠ N in atTop, k N ≤ N)
    (g : Tendsto k atTop atTop) (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a))
    (u : a ≤ 1) (j : ℕ) (t : ℝ) (x y : ThreePoint) :
    Tendsto (fun N => limUnder atTop (scan N (k N) (j+2))) atTop
      (𝓝 (-(-1:ℂ)^(j+2) * scalar (primary j) (orbitPoint a t 0 x y) /
        (Real.sqrt (j+2:ℕ):ℂ))) := by
  simp only [read_extremal]
  exact probe_limit h g e u j t x y

theorem incoming_light (N q : ℕ) [NeZero N] :
    Tendsto (fun y => mode N q true y (filled N)) atTop (𝓝 (quantum N q)) :=
  strong ⟨sea N,sea_mem N⟩ q true

end
end Theory.Giant.Sea
