import math.D3ModeValue
import math.D3ExtremalLimit
import math.ChiralNormalization

/-!
# Comparing the limiting matrix insertion with the bulk mode

The rotating probe has charge density r². Its scalar profile at
zero phase is the large-rank matrix coefficient up to an explicit
normalization and the determinant sign. This compares two computed
quantities. It does not assert a worldvolume interaction vertex.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open KaluzaKlein Filter Topology

variable {k : ℕ → ℕ} {a r : ℝ}

theorem probe_limit (h : ∀ᶠ N in atTop, k N ≤ N) (g : Tendsto k atTop atTop)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) (u : a ≤ 1)
    (j : ℕ) (t : ℝ) (x y : ThreePoint) :
    Tendsto (fun N => extremal N (k N) (j+2)) atTop
      (𝓝 (-(-1:ℂ)^(j+2) * scalar (primary j) (orbitPoint a t 0 x y) /
        (Real.sqrt (j+2:ℕ):ℂ))) := by
  rw [orbit_value j a t x y u, mul_div_assoc,← Complex.ofReal_div,
    ← Real.sqrt_div (pow_nonneg (sub_nonneg.mpr u) _)]
  exact extremal_limit h g e (by omega)

theorem from_rotation (h : ∀ᶠ N in atTop, k N ≤ N) (g : Tendsto k atTop atTop)
    (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 (momentum 1 r 0 1)))
    (j : ℕ) (t : ℝ) (x y : ThreePoint) :
    Tendsto (fun N => extremal N (k N) (j+2)) atTop
      (𝓝 (-(-1:ℂ)^(j+2) * scalar (primary j) (orbitPoint (r^2) t 0 x y) /
        (Real.sqrt (j+2:ℕ):ℂ))) := by
  rw [(rotating 1 hr.1).2.2,one_mul] at e
  exact probe_limit h g e (sub_nonneg.mp (Giant.circle hr)) _ _ _ _

theorem mode_factor {N q : ℕ} (d : 0 < N) (u : 0 < q) (s : ℂ) :
    s / (Real.sqrt q:ℂ) = (4*(N:ℂ)/(q+1)) * ((scale N q:ℂ) * s) := by
  have z : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne'
  have v : (q:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have w : (Real.sqrt q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [scale]
  push_cast
  field_simp

end
end Theory.Giant.Sea
