import math.BMNCutoffSplit

/-!
# The four coefficient limits in the energy equation
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Real Modes Filter Topology
variable {ι : Type*} {F : Filter ι} {M : ι → ℕ} {z e : ι → ℝ} {g : ℝ} {n : ℕ}

structure Regime (F : Filter ι) (M : ι → ℕ) (z : ι → ℝ) : Prop where
  grows : Tendsto M F atTop
  small : Tendsto z F (𝓝 0)
  positive : ∀ᶠ i in F, 0 < z i

def LevelAt (F : Filter ι) (M : ι → ℕ) (z : ι → ℝ) (g : ℝ) (e : ι → ℝ) :=
  ∀ᶠ i in F, Level (M i) g (z i) (e i)

theorem offset_one (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) :
    Tendsto (fun i => offset (M i) g n (e i) (z i)) F (𝓝 1) := by
  simpa only [offset,system,zero_mul,add_zero] using
    (r.small.mul (primary hg r.grows he)).const_add 1

theorem det_limit (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) :
    Tendsto (fun i => detPart (M i) g n (e i) (z i)) F (𝓝 (-slope g)) := by
  simpa only [detPart,mainTerm,crossTerm,slope,zero_mul,one_mul,zero_sub] using
    (r.small.mul ((mixed hg r.grows he).pow 2)).sub
      ((offset_one hg r he).mul (dominant hg r.grows he))

theorem initial_limit (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) :
    Tendsto (fun i => initial (M i) g n (e i) (z i)) F (𝓝 (Modes.shift g n)) := by
  rw [← diagonal_shift hg.le]
  simpa only [initial,one_mul] using
    ((offset_one hg r he).mul_const (heavy g n ^ 2)).const_sub (light g n ^ 2)

theorem change_limit (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) :
    Tendsto (fun i => change (M i) g n (e i)) F (𝓝 (-(light g n^2 * slope g))) := by
  have a := ((mixed hg r.grows he).const_mul (2*light g n*heavy g n)).div_atTop
    (count_grows.comp r.grows)
  simpa only [Function.comp_def,change,crossTerm,mainTerm,slope,zero_sub] using
    a.sub ((dominant hg r.grows he).const_mul (light g n ^ 2))

def denom (g q : ℝ) := 1-q*slope g
def topValue (g : ℝ) (n : ℕ) (q : ℝ) := Modes.shift g n - q*(light g n^2 * slope g)

theorem determinant_limit (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) {q : ℝ}
    (hq : Tendsto (fun i => load (M i) (z i)) F (𝓝 q)) :
    Tendsto (fun i => (system (M i) g n (e i) (z i)).det) F (𝓝 (denom g q)) := by
  simp_rw [split_det]
  simpa only [mul_neg,← sub_eq_add_neg,denom] using
    (offset_one hg r he).add (hq.mul (det_limit hg r he))

theorem value_limit (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) {q : ℝ}
    (hq : Tendsto (fun i => load (M i) (z i)) F (𝓝 q)) :
    Tendsto (fun i => value (M i) g n (e i) (z i)) F (𝓝 (topValue g n q)) := by
  simp_rw [split_value]
  simpa only [mul_neg,← sub_eq_add_neg,topValue] using
    (initial_limit hg r he).add (hq.mul (change_limit hg r he))

theorem equations (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) (h : LevelAt F M z g e) :
    ∀ᶠ i in F, response g n (e i) (z i) * (system (M i) g n (e i) (z i)).det =
      value (M i) g n (e i) (z i) := by
  filter_upwards [he.eventually (regular_near hg n),r.grows.eventually (eventually_ge_atTop n),
    r.positive,h] with i a b c d
  exact response_eq hg.le b c a d

end
end Theory.PlaneWave.Cutoff
