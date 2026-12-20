import math.BMNBetheScaled

/-!
# Small-coupling solutions at each fixed charge
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def push (J : ℕ) (d g x : ℝ) :=
  x*band J x / (freq J g x+1) * response d x (freq J g x) / (J+1)

def displacement (J n : ℕ) :=
  -firstCoeff J n * sin (angle J n) * cos (angle J n) / (2*(J+1))

variable {J n : ℕ} {g d x : ℝ}

theorem angle_pos (J : ℕ) (hn : 0 < n) : 0 < angle J n := by
  unfold angle
  positivity

theorem near_push (d : ℝ) (hn : 0 < n) (h : 2*n ≤ J) : Near (push J d) (angle J n) := by
  let a := angle J n
  have c : 0 < cos a := cos_pos_of_mem_Ioo
    ⟨by linarith [angle_pos J hn,pi_pos],angle_lt h⟩
  have p : sinc a ≠ 0 := by
    have x : 0 < a := angle_pos J hn
    rw [sinc_of_ne_zero x.ne']
    exact div_ne_zero (sin_pos_of_pos_of_lt_pi x (by
      have : a < π/2 := angle_lt h
      linarith [pi_pos])).ne' x.ne'
  have b : Continuous (fun q : ℝ × ℝ => band J q.2) := by unfold band waveNumber; fun_prop
  have f : Continuous (fun q : ℝ × ℝ => freq J q.1 q.2) := by
    unfold freq band waveNumber
    fun_prop
  have k := near_response d (p := (0,a)) continuous_snd f c p (by simp [freq])
  filter_upwards [k] with q r
  have hp : 0 ≤ freq J q.1 q.2 := sqrt_nonneg _
  exact ((((continuousAt_snd.mul b.continuousAt).div
    (f.continuousAt.add continuousAt_const) (by dsimp; positivity)).mul r).div_const _)

theorem push_at_zero (J n : ℕ) (d : ℝ) :
    push J d 0 (angle J n) = displacement J n := by
  rw [push,show freq J 0 (angle J n) = 1 by simp [freq],response_flat,band_eq,
    displacement,← sinc_identity (angle J n)]
  field_simp
  ring

theorem weak_branch (J n : ℕ) (d : ℝ) (hg : 0 ≤ g) (hx : x ∈ Ioo (-(π/2)) (π/2)) :
    Branch J n d x (freq J g x) ↔ x-angle J n = g*push J d g x := by
  rw [branch_iff J n d hx (freq_pos J hg x),freq_shift J hg,← nodes J n,
    push,← mul_div_assoc g _ ((J:ℝ)+1),eq_div_iff (by positivity)]
  constructor <;> intro u <;> linear_combination u

theorem weak_solutions (d : ℝ) (hn : 0 < n) (h : 2*n ≤ J) :
    ∃ x : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, Solution J n g d (x g)) ∧
      Tendsto x (𝓝[>] 0) (𝓝 (angle J n)) := by
  obtain ⟨x,hx,u⟩ := (near_push d hn h).roots
  refine ⟨x,?_,hx⟩
  filter_upwards [self_mem_nhdsWithin,u,hx.eventually (lt_mem_nhds (angle_pos J hn)),
    hx.eventually (gt_mem_nhds (angle_lt h))] with g hg r p q
  have gp : 0 < g := hg
  exact ⟨p,q,(weak_branch J n d gp.le ⟨lt_trans (by linarith [pi_pos]) p,q⟩).mpr r⟩

theorem weak_rate {x : ℝ → ℝ} (hn : 0 < n) (h : 2*n ≤ J)
    (s : ∀ᶠ g in 𝓝[>] 0, Solution J n g d (x g))
    (hx : Tendsto x (𝓝[>] 0) (𝓝 (angle J n))) :
    Tendsto (fun g => (x g-angle J n)/g) (𝓝[>] 0) (𝓝 (displacement J n)) := by
  rw [← push_at_zero J n d]
  refine (near_push d hn h).rate (t := fun g => g) nhdsWithin_le_nhds hx ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with g hg
    exact ne_of_gt (show 0 < g from hg)
  filter_upwards [self_mem_nhdsWithin,s] with g hg k
  exact (weak_branch J n d (show 0 < g from hg).le k.in_range).mp k.branch

end
end Theory.PlaneWave.Bethe
