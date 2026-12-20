import math.BMNCutoffLimits

/-!
# A necessary and sufficient rate for retaining the original energy shift
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Real Filter Topology
variable {ι : Type*} {F : Filter ι} {M : ι → ℕ} {z e : ι → ℝ} {g q : ℝ} {n : ℕ}

theorem recover_ratio {s d v : ι → ℝ} {D V : ℝ}
    (hd : Tendsto d F (𝓝 D)) (hv : Tendsto v F (𝓝 V))
    (h : ∀ᶠ i in F, s i * d i = v i) (p : D ≠ 0) :
    Tendsto s F (𝓝 (V/D)) := by
  apply (hv.div hd p).congr'
  filter_upwards [h,hd.eventually_ne p] with i hi k
  exact (div_eq_iff k).mpr hi.symm

theorem ratio_blowup {s d v : ι → ℝ} {V : ℝ}
    (hd : Tendsto d F (𝓝 0)) (hv : Tendsto v F (𝓝 V))
    (h : ∀ᶠ i in F, s i * d i = v i) (p : V ≠ 0) :
    Tendsto (fun i => |s i|) F atTop := by
  have a : Tendsto (fun i => |d i|) F (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hd.abs,?_⟩
    filter_upwards [h,hv.eventually_ne p] with i hi k
    exact abs_pos.mpr (right_ne_zero_of_mul (hi.trans_ne k))
  apply (hv.abs.pos_mul_atTop (abs_pos.mpr p) (tendsto_inv_nhdsGT_zero.comp a)).congr'
  filter_upwards [h,hv.eventually_ne p] with i hi k
  have e : d i ≠ 0 := right_ne_zero_of_mul (hi.trans_ne k)
  simp only [Function.comp_def,← hi,abs_mul,mul_inv_cancel_right₀ (abs_pos.mpr e).ne']

theorem heavy_pos (hg : 0 < g) (n : ℕ) : 0 < heavy g n := by
  rw [heavy_eq hg.le]
  exact mul_pos (by positivity) (Modes.tail_pos hg n)

theorem finite_load (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) (h : LevelAt F M z g e)
    (hq : Tendsto (fun i => load (M i) (z i)) F (𝓝 q)) (d : denom g q ≠ 0) :
    Tendsto (fun i => response g n (e i) (z i)) F (𝓝 (topValue g n q / denom g q)) :=
  recover_ratio (determinant_limit hg r he hq) (value_limit hg r he hq)
    (equations hg r he h) d

theorem critical (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) (h : LevelAt F M z g e)
    (hq : Tendsto (fun i => load (M i) (z i)) F (𝓝 q)) (d : denom g q = 0) :
    Tendsto (fun i => |response g n (e i) (z i)|) F atTop := by
  have a := determinant_limit hg r he hq
  rw [d] at a
  apply ratio_blowup a (value_limit hg r he hq) (equations hg r he h)
  have p : topValue g n q = -heavy g n^2 := by
    rw [topValue,← diagonal_shift hg.le]
    unfold denom at d
    linear_combination (light g n)^2*d
  rw [p]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (heavy_pos hg n).ne')

theorem threshold (hg : 0 < g) (r : Regime F M z)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) (h : LevelAt F M z g e) :
    Tendsto (fun i => response g n (e i) (z i)) F (𝓝 (Modes.shift g n)) ↔
      Tendsto (fun i => load (M i) (z i)) F (𝓝 0) := by
  constructor
  · intro t
    have a := (t.mul (offset_one hg r he)).sub (initial_limit hg r he)
    have b := (change_limit hg r he).sub (t.mul (det_limit hg r he))
    have u : -(light g n^2 * slope g) - Modes.shift g n * -slope g ≠ 0 := by
      rw [← diagonal_shift hg.le,show -(light g n^2 * slope g) -
        (light g n^2-heavy g n^2)* -slope g = -(heavy g n^2*slope g) by ring]
      have k := heavy_pos hg n
      unfold slope
      exact neg_ne_zero.mpr (by positivity)
    rw [mul_one,sub_self] at a
    have v := recover_ratio (s := fun i => load (M i) (z i)) b a
      (by
        filter_upwards [he.eventually (regular_near hg n),r.grows.eventually
          (eventually_ge_atTop n),r.positive,h] with i hi hn hz hl
        exact (isolate hg.le hn hz hi hl).symm) u
    simpa using v
  intro t
  simpa [topValue,denom] using finite_load hg r he h t (by simp [denom])

end
end Theory.PlaneWave.Cutoff
