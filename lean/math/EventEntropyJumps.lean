import math.EventEntropySpacing
import math.EventEntropyRealOdds

/-!
# A finite alphabet with path consistent jumps

Use the continuous interpolation only on selected masses. Exact
agreement of the unitary exchange with this law forces uniform
spacing in squared mass, with an arbitrary offset. The gate
realizes the comparison between every pair of these levels.
-/
namespace Theory.EventGeometry.Entropy.Register
noncomputable section
open Real Set Filter Topology

variable {G : ℝ} {b : ℕ}

def spaced (L : Ladder G) (b : ℕ) :=
  ∀ n, L.units n / 4 = L.units 0 / 4 + n*log b

def pairs (L : Ladder G) (b : ℕ) :=
  ∀ n m : ℕ, n ≤ m →
    (states b m:ℝ)/states b n = ideal G (L.mass m) (L.mass n)

theorem ideal_units (L : Ladder G) (n m : ℕ) :
    log (ideal G (L.mass m) (L.mass n)) = L.units m/4-L.units n/4 := by
  rw [ideal,log_exp,L.units_eq,L.units_eq]
  ring

theorem characterize (L : Ladder G) (a : 1 < b) : pairs L b ↔ spaced L b := by
  have p (i) : 0 < (states b i:ℝ) := by exact_mod_cast nonempty a i
  have u (i) : log (states b i) = i * log b := entropy a i
  constructor
  · intro e n
    have t := ideal_units L 0 n
    rw [← e _ _ (Nat.zero_le _),log_div (p n).ne' (p 0).ne',u,u,Nat.cast_zero] at t
    linarith
  intro e n m _
  apply Real.log_injOn_pos (div_pos (p m) (p n)) (exp_pos _)
  change log _ = log (ideal G (L.mass m) (L.mass n))
  rw [ideal_units,log_div (p m).ne' (p n).ne',u,u,e m,e n]
  ring

theorem increments (L : Ladder G) (a : 1 < b) :
    pairs L b ↔ ∀ n, L.z n - 4*π*G*L.gap n^2 = log b := by
  rw [characterize L a]
  constructor
  · intro e n
    rw [← L.correct,step,sub_div,e (n+1),e n]
    push_cast
    ring
  intro e n
  induction n with
  | zero => simp
  | succ n ih =>
    have d := L.correct n
    rw [step,e,sub_div] at d
    push_cast
    linarith only [d,ih]

theorem exists_units (g : 0 < G) (a : 1 < b) :
    ∃ L : Ladder G, pairs L b ∧ ∀ n, L.units n / 4 = (n+1:ℝ)*log b := by
  have h : 0 < log b/(4*π*G) := div_pos (digit a) (by positivity)
  let L := levels g h
  have u (n) : L.units n / 4 = (n+1:ℝ)*log b := by
    rw [L.units_eq,show L.mass n ^ 2 = _ from level_sq h n]
    field_simp
    ring
  refine ⟨L,(characterize L a).mpr (fun n => ?_),u⟩
  rw [u,u,Nat.cast_zero]
  ring

theorem between (a : 1 < b) {n m : ℕ} (t : n ≤ m) :
    ∃ U : Scatter (states b n) (states b m), U.absorb = 1 ∧
      U.emit = 1/(b:ℝ)^(m-n) ∧ 0 < U.emit := by
  let U := gate (monotone_nat_of_le_succ (grows a) t)
  have u : U.absorb = 1 := unit _ (nonempty a n)
  have p : 0 < (states b n:ℝ) := by exact_mod_cast nonempty a n
  have q : 0 < (b:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a
  have k : (states b m:ℝ) = states b n * (b:ℝ)^(m-n) := by
    rw [count,count,Nat.cast_pow,Nat.cast_pow,← pow_add,Nat.add_sub_of_le t]
  have v := U.balance (nonempty a n) (nonempty a m)
  rw [u,mul_one,k,mul_assoc] at v
  have e : U.emit = 1/(b:ℝ)^(m-n) := by
    rw [eq_div_iff (by positivity),mul_comm]
    apply mul_left_cancel₀ p.ne'
    rwa [mul_one,eq_comm]
  exact ⟨U,u,e,by rw [e]; positivity⟩

theorem full (L : Ladder G) (a : 1 < b) (h : pairs L b) (n m : ℕ) (t : n ≤ m) :
    ∃ U : Scatter (states b n) (states b m), U.absorb = 1 ∧
      U.emit = 1/(b:ℝ)^(m-n) ∧ U.absorb/U.emit = ideal G (L.mass m) (L.mass n) := by
  obtain ⟨U,u,e,v⟩ := between a t
  exact ⟨U,u,e,(U.ratio (nonempty a n) (nonempty a m) v).trans (h _ _ t)⟩

theorem separated (L : Ladder G) (a : 1 < b) (h : pairs L b) (n : ℕ) :
    0 < (process a).net n * L.light n ∧ (process a).net n * L.light n < 1 := by
  have t := (increments L a).mp h n
  have v := L.gravity
  have w := L.gap_pos n
  have k := sub_pos.mpr (one_lt_exp_iff.mpr (L.z_pos n))
  have i : log b < L.z n :=
    t ▸ sub_lt_self _ (by positivity : 0 < 4*π*G*L.gap n^2)
  have r : 1 < (b:ℝ) := by exact_mod_cast a
  rw [(probabilities a n).2.2.2,L.spectrum,mul_one_div]
  refine ⟨div_pos (sub_pos.mpr r) k, (div_lt_one k).mpr (sub_lt_sub_right ?_ _)⟩
  simpa only [exp_log (one_pos.trans r)] using exp_lt_exp.mpr i
theorem approaches (L : Ladder G) (a : 1 < b) (h : pairs L b) :
    Tendsto L.z atTop (𝓝 (log b)) := by
  have u := (L.fine.const_mul 2).const_sub 4
  rw [mul_zero,sub_zero] at u
  have r := (tendsto_const_nhds (x:=4*log b)).div u (by norm_num : (4:ℝ) ≠ 0)
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at r
  apply r.congr
  intro n
  have t : step L.units n / 4 = log b :=
    (L.correct n).trans ((increments L a).mp h n)
  change 4*log b/(4-2*(L.gap n/L.mass (n+1))) = L.z n
  rw [← L.scale,← t]
  have k := L.inc n
  have z := L.z_pos n
  field_simp

theorem compatible (L : Ladder G) (a : 1 < b) (h : pairs L b) :
    (process a).Agrees L.light := by
  have p : 1 < (b:ℝ) := by exact_mod_cast a
  have u := ((Real.continuous_exp.tendsto _).comp (approaches L a h)).sub_const 1
  rw [exp_log (one_pos.trans p)] at u
  have t := (tendsto_const_nhds (x:=(b:ℝ)-1)).div u (sub_pos.mpr p).ne'
  rw [div_self (sub_pos.mpr p).ne'] at t
  apply t.congr
  intro n
  rw [(probabilities a n).2.2.2,L.spectrum,mul_one_div]
  rfl

end
end Theory.EventGeometry.Entropy.Register
