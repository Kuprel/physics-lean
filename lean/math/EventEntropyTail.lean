import math.EventEntropySpacing

/-!
# An explicit remainder for a stationary adjacent comparison

The comparison uses the upper mass for every adjacent jump.
After subtracting area over four and an alphabet dependent
logarithm the entropy has a limit, with a bound at every level.
-/
namespace Theory.EventGeometry.Entropy.Register
noncomputable section
open Real Set Filter Topology

variable {G : ℝ} {b : ℕ}

theorem interval {x y : ℝ} (p : 0 < x) (h : x < y) :
    0 ≤ log (y/x) - (y-x)/y ∧
    log (y/x) - (y-x)/y ≤ y*(y-x)*(1/x^2-1/y^2) := by
  have q := p.trans h
  have v := div_pos q p
  constructor
  · apply sub_nonneg.mpr
    rw [show (y-x)/y = 1-(y/x)⁻¹ by field_simp]
    exact one_sub_inv_le_log_of_pos v
  have e := log_le_sub_one_of_pos v
  calc
    _ ≤ y/x - 1 - (y-x)/y := sub_le_sub_right e _
    _ = y*(y-x)*(1/x^2-1/y^2) - ((y-x)/x)^2 := by field_simp; ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

variable (a : 1 < b) (L : Ladder G)

/-- The excess of a quarter area plus a logarithm over the count. -/
def residual (b : ℕ) (L : Ladder G) (n : ℕ) :=
  L.units n / 4 + log b / 4 * log (L.units n) - log (states b n)

def bound (b : ℕ) (L : Ladder G) (n : ℕ) := (log b)^2/L.units n

theorem area_pos (n : ℕ) : 0 < L.units n := by
  have g := L.gravity
  have p := L.pos n
  rw [L.units_eq]
  positivity

theorem scale_step (n : ℕ) :
    step (fun i => log (L.units i)) n = 2*log (L.mass (n+1)/L.mass n) := by
  have g := L.gravity
  have x := L.pos n
  have y := L.pos (n+1)
  have k : 16*π*G ≠ 0 := by positivity
  rw [step,L.units_eq,L.units_eq,log_mul k (by positivity),log_mul k (by positivity),
    log_pow,log_pow,log_div y.ne' x.ne']
  push_cast
  ring

theorem delta (n : ℕ) (e : L.z n = log b) :
    step (residual b L) n = log b / 2 *
      (log (L.mass (n+1)/L.mass n)-L.gap n/L.mass (n+1)) := by
  have g := L.gravity
  have y := L.pos (n+1)
  have t := L.correct n
  rw [step,e] at t
  have d : log b/2 * (L.gap n/L.mass (n+1)) = 4*π*G*L.gap n^2 := by
    rw [← e,Ladder.z]
    field_simp
    ring
  have s := scale_step L n
  rw [step] at s
  rw [step,residual,residual,count,count,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]
  push_cast
  linarith only [t,d,congrArg (fun z => log b / 4 * z) s]

theorem spread (n : ℕ) (e : L.z n = log b) :
    bound b L n - bound b L (n+1) =
      log b / 2 * (L.mass (n+1)*L.gap n *
        (1/L.mass n^2-1/L.mass (n+1)^2)) := by
  have g := L.gravity
  have x := L.pos n
  have y := L.pos (n+1)
  rw [bound,bound,L.units_eq,L.units_eq,← e,Ladder.z]
  field_simp
  ring

include a

theorem control (n : ℕ) (e : L.z n = log b) :
    0 ≤ step (residual b L) n ∧
    step (residual b L) n ≤ bound b L n - bound b L (n+1) := by
  have h := interval (L.pos n) (L.grows n)
  have t : 0 ≤ log b/2 := (half_pos (digit a)).le
  rw [delta L n e,spread L n e]
  exact ⟨mul_nonneg t h.1,mul_le_mul_of_nonneg_left h.2 t⟩

theorem constant (e : ∀ n, L.z n = log b) :
    ∃ C, Tendsto (residual b L) atTop (𝓝 C) ∧
      ∀ n, residual b L n ≤ C ∧ C ≤ residual b L n + bound b L n := by
  have i : Monotone (residual b L) :=
    monotone_nat_of_le_succ fun n => sub_nonneg.mp (control a L n (e n)).1
  have j : Antitone (fun n => residual b L n + bound b L n) := by
    apply antitone_nat_of_succ_le
    intro n
    have u := (control a L n (e n)).2
    rw [step] at u
    linarith only [u]
  have r (n) : residual b L n ≤ residual b L n + bound b L n :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (area_pos L n).le)
  have d (n m) : residual b L m ≤ residual b L n + bound b L n := by
    rcases le_total n m with h|h
    · exact (r m).trans (j h)
    exact (i h).trans (r n)
  have t : BddAbove (range (residual b L)) :=
    ⟨_,by rintro _ ⟨m,rfl⟩; exact d 0 m⟩
  exact ⟨_,tendsto_atTop_ciSup i t,fun n => ⟨le_ciSup t n,ciSup_le (d n)⟩⟩

end
end Theory.EventGeometry.Entropy.Register
