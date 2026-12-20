import math.EventEntropyRound

/-!
# A concrete family with gaps of the order of the temperature

The squared mass step is an arbitrary positive parameter. It is
not fitted to the state count.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

namespace Ladder

theorem bounded {G : ℝ} (L : Ladder G) {a : ℝ} (p : 0 < a) (h : ∀ n, a ≤ L.z n) :
    Tendsto (fun n : ℕ => L.light n/(n+1:ℝ)) atTop (𝓝 0) := by
  let b := 1/(exp a-1)
  have t : Tendsto (fun n : ℕ => b/(n+1:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => div_nonneg (L.positive n).le (by positivity)) (fun n => ?_)
  rw [L.spectrum]
  exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le
    (sub_pos.mpr (one_lt_exp_iff.mpr p)) (sub_le_sub_right (exp_le_exp.mpr (h n)) _))
    (by positivity)

end Ladder

variable {G μ : ℝ}

def level (μ : ℝ) (n : ℕ) := √(μ*(n+1:ℝ))

theorem level_pos (p : 0 < μ) (n) : 0 < level μ n := by unfold level; positivity

theorem level_sq (p : 0 < μ) (n) : level μ n ^ 2 = μ*(n+1:ℝ) :=
  sq_sqrt (by positivity)

theorem level_step (p : 0 < μ) (n : ℕ) :
    step (level μ) n * (level μ (n+1)+level μ n) = μ := by
  rw [step,mul_comm,← sq_sub_sq,level_sq p,level_sq p]
  push_cast
  ring

theorem level_large (p : 0 < μ) : Tendsto (level μ) atTop atTop :=
  tendsto_sqrt_atTop.comp
    (((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop p)

theorem level_fine (p : 0 < μ) :
    Tendsto (fun n => step (level μ) n/level μ (n+1)) atTop (𝓝 0) := by
  have a := (level_large p).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n => level μ (n+1)) atTop atTop at a
  have v := tendsto_atTop_mono (fun n => le_add_of_nonneg_right (level_pos p n).le) a
  have k := ((tendsto_const_nhds (x:=μ)).div_atTop v).div_atTop a
  apply k.congr
  intro n
  have h := add_pos (level_pos p (n+1)) (level_pos p n)
  exact congrArg (fun x => x/level μ (n+1)) (eq_div_iff h.ne' |>.mpr (level_step p n)).symm

def levels (g : 0 < G) (p : 0 < μ) : Ladder G where
  gravity := g
  mass := level μ
  pos := level_pos p
  grows n := by
    apply (sq_lt_sq₀ (level_pos p n).le (level_pos p (n+1)).le).mp
    rw [level_sq p,level_sq p]
    push_cast
    linarith
  large := level_large p
  fine := level_fine p

theorem example_count (g : 0 < G) (p : 0 < μ) :
    let L := levels g p
    ∃ S : States, S.count 0 = 1 ∧ S.Agrees L.light ∧
      Tendsto (fun n => log (S.count n)/(L.area n/G)) atTop (𝓝 (1/4)) := by
  let L := levels g p
  apply L.realizes
  refine L.bounded (a:=4*π*G*μ) (by positivity) (fun n => ?_)
  have e : L.gap n * (L.mass (n+1)+L.mass n) = μ := level_step p n
  have w := mul_le_mul_of_nonneg_left (L.grows n).le (L.gap_pos n).le
  rw [Ladder.z]
  have u := mul_le_mul_of_nonneg_left
    (show μ ≤ 2*L.mass (n+1)*L.gap n by linarith only [e,w])
    (by positivity : 0 ≤ 4*π*G)
  linarith only [u]

end
end Theory.EventGeometry.Entropy
