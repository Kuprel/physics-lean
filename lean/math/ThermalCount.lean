import math.ThermalCopies
import math.CardyCount

/-!
# A state count with no gravitational parameters

Scale both target energies by s². The relative width tends to zero.
The leading logarithm comes from counting finite sets of occupied
modes with the two cylinder Hamiltonians.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open Real Filter Topology

variable {n : ℕ} {E F : ℝ}

def spread (hn : 0 < n) (E F : ℝ) := CardyCount.width (copies hn rfl) E F

def window (hn : 0 < n) (E F : ℝ) : Set (System n) :=
  {u | |plus n u - E| ≤ 4 * spread hn E F * E ∧
       |minus n u - F| ≤ 4 * spread hn E F * F}

def logCount (hn : 0 < n) (E F s : ℝ) :=
  log ((window hn (s^2 * E) (s^2 * F)).ncard : ℝ) / s

def growth (n : ℕ) (E F : ℝ) :=
  2 * π * (√((n:ℝ)*E/12) + √((n:ℝ)*F/12))

theorem scale_limit (h : 0 < E) :
    Tendsto (fun s : ℝ => s^2 * E) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_mul_const h

theorem populated (hn : 0 < n) (he : 0 < E) (hf : 0 < F) :
    ∀ᶠ s : ℝ in atTop, (window hn (s^2*E) (s^2*F)).Finite ∧
      0 < (window hn (s^2*E) (s^2*F)).ncard := by
  let S := copies hn rfl
  have h := CardyCount.grows S.positive (scale_limit he)
  have g := CardyCount.grows S.positive (scale_limit hf)
  let d := max (((n:ℝ)/2)/12) (8 * CardyCount.D S)
  filter_upwards [(scale_limit he).eventually (eventually_gt_atTop 0),
    (scale_limit hf).eventually (eventually_gt_atTop 0),
    h.eventually (eventually_ge_atTop d), g.eventually (eventually_ge_atTop d)] with s e f x y
  have a : CardyCount.Large S (s^2*E) (s^2*F) :=
    ⟨e,f,le_min ((le_max_left _ _).trans x) ((le_max_left _ _).trans y),
      le_min ((le_max_right _ _).trans x) ((le_max_right _ _).trans y)⟩
  have r := CardyCount.cardy S a
  exact ⟨r.1,r.2.1⟩

theorem scale_growth (n : ℕ) (E F : ℝ) {s : ℝ} (hs : 0 < s) :
    BTZ.cardy (n/2) (s^2*E) (s^2*F) = s * growth n E F := by
  have u (x : ℝ) : √((n:ℝ)/2*(s^2*x)/6) = s*√((n:ℝ)*x/12) := by
    rw [show (n:ℝ)/2*(s^2*x)/6 = s^2*((n:ℝ)*x/12) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  rw [BTZ.cardy,u,u,growth]
  ring

theorem microscopic (hn : 0 < n) (he : 0 < E) (hf : 0 < F) :
    Tendsto (fun s : ℝ => spread hn (s^2*E) (s^2*F)) atTop (𝓝 0) ∧
    Tendsto (logCount hn E F) atTop (𝓝 (growth n E F)) := by
  have a := CardyCount.asymptotic (copies hn rfl) (scale_limit he) (scale_limit hf)
  refine ⟨a.1,?_⟩
  have g : 0 < growth n E F := by unfold growth; positivity
  have h := a.2.mul_const (growth n E F)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [scale_growth n E F hs,← div_div,div_mul_cancel₀ _ g.ne']
  rfl

end
end Theory.ThermalCircle
