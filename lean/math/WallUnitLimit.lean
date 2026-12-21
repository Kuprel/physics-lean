import math.WallReadings

/-!
# The unit-step autocorrelation at a diffusive separation

Compare with a difference of length h in diffusion units. Its
autocorrelation follows from three point values. The displacement
bound costs at most 12h after normalization, so h can finally tend
to zero.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

variable {X : Type*} {l : Filter X} {n : X → ℕ} {t : ℕ → ℝ} {m s h : ℝ} {d k : ℕ → ℕ}
  {Y V U : X → ℝ} {f : X → ℕ → ℝ}

def Controlled (U V : ℝ) (f : ℕ → ℝ) :=
  ∀ (d k : ℕ), 0 < k → k ≤ d → ∀ η : ℝ, 0 < η → (k:ℝ)^2*U ≤ η^2*V →
    |(k:ℝ)^2*traceDiff f d 1 - traceDiff f d k| ≤ 4*η*((k:ℝ)^2*V)

def unitValue (f : ℕ → ℝ) (V : ℝ) (d : ℕ) := traceDiff f d 1 / V

theorem Controlled.estimate {U V η : ℝ} {f : ℕ → ℝ}
    (e : Controlled U V f) (z : 0 < V) {d k : ℕ} (p : 0 < k) (a : k ≤ d)
    (q : 0 < η) (b : (k:ℝ)^2*U / V ≤ η^2) :
    |unitValue f V d - average f V d k| ≤ 4*η := by
  have g := e d k p a η q ((div_le_iff₀ z).mp b)
  have r : 0 < (k:ℝ)^2*V := by positivity
  rw [← div_le_iff₀ r,← abs_of_pos r,← abs_div] at g
  rw [sub_div,mul_div_mul_left _ _ (by positivity : (k:ℝ)^2 ≠ 0)] at g
  exact g

variable (b : Data l n t m Y V U f) (e : ∀ᶠ x in l, Controlled (U x) (V x) (f x))
include b e

theorem Data.compact_error (u : Length t m d s) (v : Length t m k h) (p : 0 < h) (a : h < s) :
    ∀ᶠ x in l, |unitValue (f x) (V x) (d (n x)) -
      WallGradient.average (f x) (V x) (d (n x)) (k (n x))| ≤ 12*h := by
  have c : 27/5*h^2 < (3*h)^2 := by nlinarith [sq_pos_of_pos p]
  filter_upwards [e,b.total,b.time.eventually (v.pos b.mass b.pos p),
    b.time.eventually (u.lt v b.mass b.pos a),(b.bending v).eventually (ge_mem_nhds c)]
    with x j y w t' r
  rw [show 12*h = 4*(3*h) by ring]
  exact j.estimate y w t'.le (by positivity) r

theorem Data.unit (u : Length t m d s) (p : 0 < s) :
    Tendsto (fun x => unitValue (f x) (V x) (d (n x))) l (𝓝 (signal s)) := by
  have q : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h < s :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p))
  have g : Tendsto (fun h => 12*h) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have a : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using a.const_mul 12
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro y j
    have k := (coarse_limit s).sub g
    rw [sub_zero] at k
    obtain ⟨h,⟨z,r⟩,a⟩ := (q.and (k.eventually (lt_mem_nhds j))).exists
    have v := walk_length (m:=m) b.late z.le
    filter_upwards [b.compact_error e u v z r,
      ((b.average u v z r).sub_const (12*h)).eventually (lt_mem_nhds a)] with x f₁ f₂
    linarith only [f₂,(abs_le.mp f₁).1]
  intro y j
  have k := (coarse_limit s).add g
  rw [add_zero] at k
  obtain ⟨h,⟨z,r⟩,a⟩ := (q.and (k.eventually (gt_mem_nhds j))).exists
  have v := walk_length (m:=m) b.late z.le
  filter_upwards [b.compact_error e u v z r,
    ((b.average u v z r).add_const (12*h)).eventually (gt_mem_nhds a)] with x f₁ f₂
  linarith only [f₂,(abs_le.mp f₁).2]

end
end Theory.WallGradient
