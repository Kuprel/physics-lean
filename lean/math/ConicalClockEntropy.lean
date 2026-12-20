import math.ConicalOrientation

/-!
# A quarter from the number of states compatible with three untimed observations

Only the three radii, the return probabilities, the circle scale and the
number of copies enter the predicted ratio. The hypotheses identify the
class of experiments in which it converges.
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open Filter Topology Real
open ThermalCircle.Exact (level Quadratic)
open ThermalCircle (growth)

def Generates (n : ℕ) (L : ℝ) (R : ℕ → Sites) (P : ℕ → Data) (A B : ℕ → ℕ) : Prop :=
  ∀ᶠ s in atTop, outer n L (level n A s) (level n B s) < (R s).a ∧
    ∃ t > 0, survey (R s) n L (level n A s) (level n B s) t = P s

def entropy (R : Sites) (n : ℕ) (L : ℝ) (p : Data) := log ((possible R n L p).ncard:ℝ)

def ratio (R : Sites) (n : ℕ) (L : ℝ) (p : Data) :=
  entropy R n L p / (inferredArea R L p / newton n L)

variable {n : ℕ} {L E F : ℝ} {A B : ℕ → ℕ} {R : ℕ → Sites} {P : ℕ → Data}

theorem readings (hn : 0 < n) (hL : 0 < L) (x : Quadratic A E) (y : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) (w : Generates n L R P A B) :
    ∀ᶠ s in atTop,
      let U := possible (R s) n L (P s)
      U.Finite ∧ 0 < U.ncard ∧
      inferredArea (R s) L (P s) = horizonArea n L (level n A s) (level n B s) ∧
      entropy (R s) n L (P s) =
        log ((states n L (level n A s) (level n B s)).ncard:ℝ) +
          if level n A s = level n B s then 0 else log 2 := by
  filter_upwards [w,populated hn hL x y he hf,
    (x.large he n).eventually (eventually_gt_atTop 0),
    (y.large hf n).eventually (eventually_gt_atTop 0)] with s hw hs ea eb
  obtain ⟨h,t,ht,r⟩ := hw
  dsimp only
  rw [← r]
  obtain ⟨a,b⟩ := multiplicity hn hL ea eb h ht hs.1
  refine ⟨a,?_,read_area hn hL ea eb h ht,entropy_cost hn hL ea eb h ht hs.1 hs.2⟩
  rw [b]
  exact mul_pos (by split <;> decide) hs.2

theorem limit (hn : 0 < n) (hL : 0 < L) (x : Quadratic A E) (y : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) (w : Generates n L R P A B) :
    Tendsto (fun s : ℕ => entropy (R s) n L (P s) / s) atTop (𝓝 (growth n E F)) := by
  let δ (s : ℕ) := if level n A s = level n B s then (0:ℝ) else log 2
  have a : Tendsto (fun s : ℕ => δ s / s) atTop (𝓝 0) := by
    have b : Tendsto (fun s : ℕ => log 2/(s:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have l := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    apply squeeze_zero _ _ b
    · intro s
      apply div_nonneg _ (by positivity)
      unfold δ
      split <;> simp [l]
    intro s
    exact div_le_div_of_nonneg_right (by unfold δ; split <;> simp [l]) (by positivity)
  have t := (degeneracy_limit hn hL x y he hf).add a
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [readings hn hL x y he hf w] with s hs
  rw [hs.2.2.2,add_div]

theorem quarter (hn : 0 < n) (hL : 0 < L) (x : Quadratic A E) (y : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) (w : Generates n L R P A B) :
    Tendsto (fun s => ratio (R s) n L (P s)) atTop (𝓝 (1/4)) := by
  have z : 0 < growth n E F := by unfold growth; positivity
  have f := (limit hn hL x y he hf w).div (area_limit hn hL x y he hf) (by positivity)
  rw [show growth n E F/(4*growth n E F) = 1/4 by field_simp] at f
  apply f.congr'
  filter_upwards [eventually_gt_atTop 0,readings hn hL x y he hf w] with s hs h
  rw [ratio,h.2.2.1]
  exact div_div_div_cancel_right₀ (by positivity : (s:ℝ) ≠ 0) _ _

end
end Theory.ThermalSphere.Clocks
