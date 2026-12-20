import math.HeightExperiment
import math.HeightResolve

/-!
# Which information returns at finite height?

For every pair of distinct charges with physical endpoints, replacing
one emission by any split of that order changes the normalized ratio
at all sufficiently large finite heights. No conclusion at small
heights follows just from the first-order limit.
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {N k l a b : ℕ} [NeZero N]

theorem forecast (h : k ≤ N) (g : l ≤ N) (u : 2 ≤ a) (v : 2 ≤ b)
    (d : a+b ≤ k) (e : k < l) (x : k-(a+b) ≠ 1) (z : l-(a+b) ≠ 1) :
    let R := experiment h g a b
    let D := distantPanel h g a b
    let c := gap N k l a b
    D.det = 0 ∧ D.read = some 1 ∧
    (∀ y, 0 < y → matrixExperiment h g a b y = R y) ∧
    0 < c ∧ (c:ℂ) * reference h g a b ≠ 0 ∧
    Tendsto (fun y : ℝ => (y:ℂ)^2 * (R y).det) atTop (𝓝 ((c:ℂ) * reference h g a b)) ∧
    Tendsto (fun y : ℝ => (y:ℂ)^2 * ((R y).ratio-1)) atTop (𝓝 (c:ℂ)) ∧
    Tendsto (fun y : ℝ => y^2 * (‖(R y).ratio‖^2-1)) atTop (𝓝 (2*c)) ∧
    ∀ᶠ y in atTop, Resolved (R y) := by
  intro R D c
  have w : D.complete := (complete_iff h g u v d e).mpr ⟨x,z⟩
  have o : D.det = 0 := neutral h g u v d e
  have f : 0 < c := gap_pos N u v e
  have r := ratio h g u v d e x z
  refine ⟨o,by rw [D.present w,(D.test w).mp o],fun _ hy => same h g a b hy,f,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr f.ne') (valid_reference h g u v d e x z),
    determinant h g u v d e,?_,power_growth r,detected r f (stable h g u v d e x z)⟩
  simpa only [Expansion,mul_one] using r

theorem calibrated (h : k ≤ N) (g : l ≤ N) (u : 2 ≤ a) (v : 2 ≤ b)
    (d : a+b ≤ k) (e : k < l) (x : k-(a+b) ≠ 1) (z : l-(a+b) ≠ 1)
    {r s m n : ℝ → ℂ} (hr : ∀ᶠ y in atTop, r y ≠ 0 ∧ s y ≠ 0 ∧ m y ≠ 0 ∧ n y ≠ 0) :
    ∀ᶠ y in atTop,
      let P := experiment h g a b y
      let Q := (matrixExperiment h g a b y).adjust (r y) (s y) (m y) (n y)
      Q.read = some P.ratio ∧ Q.det ≠ 0 ∧ 1 < P.ratio.re := by
  have w := detected (ratio h g u v d e x z) (gap_pos N u v e) (stable h g u v d e x z)
  filter_upwards [hr,w,eventually_gt_atTop 0] with y hy hw t
  obtain ⟨i,j,k',l'⟩ := hy
  dsimp only
  rw [same h g _ _ t,Panel.invariant _ i j k' l',Panel.gains]
  exact ⟨hw.2.2.1,mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero i j) k') l')
    hw.2.1,hw.2.2.2.1⟩

def exampleEight (y : ℝ) := experiment (N := 8) (k := 6) (l := 8) (by decide) le_rfl 2 2 y

theorem example_eight :
    Tendsto (fun y : ℝ => (y:ℂ)^2 * ((exampleEight y).ratio-1)) atTop (𝓝 (10981/1638)) ∧
    ∀ᶠ y in atTop, Resolved (exampleEight y) := by
  have h := forecast (by decide : 6 ≤ 8) le_rfl (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
    (by decide) (by decide) (by decide) (by decide)
  have t := h.2.2.2.2.2.2
  rw [eight] at t
  push_cast at t
  exact ⟨t.1,t.2.2⟩

end
end Theory.Giant.Sea.Height
