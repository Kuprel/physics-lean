import math.FluxComparison
import math.D3Variation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A common charge for the probe, the two circles and the matrix transition

Fix the charge from outside the comparison. Saturation fixes the probe's
size. For every admissible pair of circles, its squared size plus the
squared displacement parameter is one. The rotating solution is stationary
under fixed-endpoint variations of both angles.
-/
namespace Theory.Giant.Comparison
noncomputable section
set_option autoImplicit false
open Filter Topology Sea Droplet

def chargeAt (a : ℝ) (N : ℕ) := ⌊a*N⌋₊

def Orbit (N k : ℕ) (θ : ℝ) : Prop :=
  0 < Real.sin θ ∧ energy N (Real.sin θ) 0 1 = k ∧ momentum N (Real.sin θ) 0 1 = k ∧
  ∀ (l t : ℝ) (f g : ℝ → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g → g t = g l →
    HasDerivAt (varied N θ l t f g) 0 0

variable {a : ℝ} {N k : ℕ} {f : ℂ → ℝ}

theorem orbit_exists (hp : 0 < k) (hk : k ≤ N) : ∃ θ, Orbit N k θ := by
  have n : 0 < (N:ℝ) := by exact_mod_cast hp.trans_le hk
  have d : 0 < (k:ℝ)/N := by positivity
  have b : (k:ℝ)/N ≤ 1 := (div_le_one n).mpr (by exact_mod_cast hk)
  let θ := Real.arcsin (Real.sqrt ((k:ℝ)/N))
  have s : Real.sin θ = Real.sqrt ((k:ℝ)/N) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((k:ℝ)/N)]) (Real.sqrt_le_one.mpr b)
  have h : 0 < Real.sin θ := s.symm ▸ Real.sqrt_pos.mpr d
  have e : (N:ℝ)*Real.sin θ ^ 2 = k := by
    rw [s,Real.sq_sqrt d.le,mul_div_cancel₀ _ n.ne']
  have r := rotating N h
  exact ⟨θ,h,r.2.1.trans e,r.2.2.trans e,fun l t _ _ hf hg he => stationary N h l t hf hg he⟩

theorem common_size (hn : 0 < N) {r v w : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (h : 0 < lapseSq r v w) (e : energy N r v w = k) (j : momentum N r v w = k)
    (b : Flux.Circular (Flux.cell N) ((k:ℝ)/N) f) :
    ∃ p : ℂ, f = Flux.hole (Flux.cell N) p ∧ r^2 + ‖p‖^2 = 1 := by
  obtain ⟨p,a',b',_⟩ := (Flux.circular_iff (Flux.cell_pos hn)).mp b
  have n : 0 < (N:ℝ) := by positivity
  have t := size n hr h (e.trans j.symm)
  rw [← j,t,mul_div_cancel_left₀ _ n.ne'] at b'
  exact ⟨p,a',by linarith⟩

theorem charge_limit (h : 0 ≤ a) :
    Tendsto (fun N => (chargeAt a N:ℝ)/N) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop

theorem charge_bound (h : a ≤ 1) (N : ℕ) : chargeAt a N ≤ N := by
  simpa [chargeAt] using Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg N) h)

theorem realized (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ N in atTop, (∃ θ, Orbit N (chargeAt a N) θ) ∧
      Flux.Circular (Flux.cell N) ((chargeAt a N:ℝ)/N) (Flux.giant N (chargeAt a N)) := by
  have b := charge_bound ha.2
  have e := charge_limit ha.1.le
  filter_upwards [Flux.admissible (.of_forall b) e ha,
    (growing_charge e ha.1).eventually (eventually_gt_atTop 0)] with N g p
  exact ⟨orbit_exists p (b N),g⟩

end
end Theory.Giant.Comparison
