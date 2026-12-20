import math.EventEntropyRegister
import math.EventEntropyObservable

/-!
# Masses selected by a stationary comparison

Keep the alphabet fixed and ask where the uncorrected thermal
comparison holds exactly on adjacent transitions. The initial
mass is arbitrary. A positive root selects every later mass.
-/
namespace Theory.EventGeometry.Entropy.Register
noncomputable section
open Real Set Filter Topology

def jump (c m : ℝ) := (m + √(m^2+4*c))/2

def chain (c m : ℝ) : ℕ → ℝ
  | 0 => m
  | n+1 => jump c (chain c m n)

variable {c m G : ℝ} {b : ℕ}

theorem taller (h : 0 < c) (x : ℝ) : x < jump c x := by
  have t : x < √(x^2+4*c) :=
    (le_abs_self x).trans_lt (by
      rw [← Real.sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity)))
  rw [jump]
  linarith

theorem root (h : 0 < c) (x : ℝ) : jump c x*(jump c x-x) = c := by
  rw [jump]
  nlinarith only [sq_sqrt (show 0 ≤ x^2+4*c by positivity)]

theorem up (h : 0 < c) (m : ℝ) (n) : chain c m n < chain c m (n+1) :=
  taller h _

theorem pos (h : 0 < c) (p : 0 < m) (n) : 0 < chain c m n := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.trans (up h m n)

theorem floor (h : 0 < c) (p : 0 < m) (n : ℕ) : n*c ≤ chain c m n^2 := by
  induction n with
  | zero => simpa using sq_nonneg (chain c m 0)
  | succ n ih =>
    have k : chain c m (n+1)*(chain c m (n+1)-chain c m n) = c := root h _
    push_cast
    nlinarith only [ih,k,mul_pos (pos h p n) (sub_pos.mpr (up h m n))]

theorem unbounded (h : 0 < c) (p : 0 < m) : Tendsto (chain c m) atTop atTop := by
  have k : Tendsto (fun n : ℕ => √((n:ℝ)*c)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const h)
  refine tendsto_atTop_mono (fun n => ?_) k
  exact (sqrt_le_iff.mpr ⟨(pos h p n).le,floor h p n⟩)

theorem fine (h : 0 < c) (p : 0 < m) :
    Tendsto (fun n => step (chain c m) n/chain c m (n+1)) atTop (𝓝 0) := by
  have a := (unbounded h p).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n => chain c m (n+1)) atTop atTop at a
  apply (((tendsto_const_nhds (x:=c)).div_atTop a).div_atTop a).congr
  intro n
  have k : chain c m (n+1)*step (chain c m) n = c := root h _
  exact congrArg (fun x => x/chain c m (n+1))
    ((div_eq_iff (pos h p _).ne').mpr (by rw [mul_comm,k]))

theorem digit (a : 1 < b) : 0 < log (b:ℝ) :=
  log_pos (by exact_mod_cast a)

def quantum (G : ℝ) (b : ℕ) := log b/(8*π*G)

theorem positive (g : 0 < G) (a : 1 < b) : 0 < quantum G b :=
  div_pos (digit a) (by positivity)

def series (g : 0 < G) (a : 1 < b) (p : 0 < m) : Ladder G where
  gravity := g
  mass := chain (quantum G b) m
  pos := pos (positive g a) p
  grows := up (positive g a) _
  large := unbounded (positive g a) p
  fine := fine (positive g a) p

theorem fixed (g : 0 < G) (a : 1 < b) (p : 0 < m) (n : ℕ) :
    (series g a p).z n = log b := by
  have e : (series g a p).mass (n+1)*(series g a p).gap n = quantum G b :=
    root (positive g a) _
  rw [Ladder.z,mul_assoc,e,quantum,mul_div_cancel₀ _ (by positivity)]

theorem adjacent (L : Ladder G) (a : 1 < b) (n : ℕ) :
    (process a).net n * L.light n = 1 ↔ L.z n = log b := by
  have h := sub_pos.mpr (one_lt_exp_iff.mpr (L.z_pos n))
  have t : 0 < (b:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a
  rw [(probabilities a n).2.2.2,L.spectrum,mul_one_div,div_eq_iff h.ne',one_mul,
    sub_left_inj]
  exact ⟨fun k => by rw [k,log_exp],fun k => by rw [k,exp_log t]⟩

theorem determined (L : Ladder G) (a : 1 < b) (n : ℕ) :
    (process a).net n * L.light n = 1 ↔
      L.mass (n+1) = jump (quantum G b) (L.mass n) := by
  have g := L.gravity
  have h := positive g a
  rw [adjacent L a,Ladder.z,mul_assoc,mul_comm (8*π*G),← eq_div_iff_mul_eq (by positivity : 8*π*G ≠ 0)]
  change L.mass (n+1)*(L.mass (n+1)-L.mass n) = quantum G b ↔ _
  refine ⟨fun u => ?_,fun e => by rw [e]; exact root h _⟩
  have w := root h (L.mass n)
  have j := taller h (L.mass n)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (L.mass (n+1)-jump (quantum G b) (L.mass n))*
      (L.mass (n+1)+jump (quantum G b) (L.mass n)-L.mass n) = 0 by
      nlinarith only [w,u])).resolve_right
  linarith only [j,L.pos (n+1)]

end
end Theory.EventGeometry.Entropy.Register
