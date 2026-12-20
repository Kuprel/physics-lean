import math.ThermalExchange

/-!
# An explicit spectrum at central charge one half

Take pairs of antiperiodic occupation sets with even total parity,
together with pairs of positive integer occupation sets. In the
periodic summand the parity projection leaves one ground state.
This is the diagonal Ising spectrum on the cylinder. All traces
below sum individual states with multiplicity one.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open Real ModularSpectrum

abbrev Pair := Modes × Modes

def evenSector : Set Pair := {u | (-1:ℝ)^(u.1.card+u.2.card) = 1}

abbrev State := ↥evenSector ⊕ Pair

def vacuum : State := Sum.inl ⟨(∅,∅),by simp [evenSector]⟩

def side (f : Pair → Modes) : State → ℝ
  | .inl u => energy (1/2) (-1/48) (f u.val)
  | .inr u => energy 1 (1/24) (f u)

def left := side Prod.fst
def right := side Prod.snd

theorem floor_side (f : Pair → Modes) (u : State) : -(1/2)/24 ≤ side f u := by
  cases u <;> simp only [side,energy]
  · exact le_add_of_le_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
  exact le_add_of_le_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)

theorem ground_side (f : Pair → Modes) (h : f (∅,∅) = ∅) :
    side f vacuum = -(1/2)/24 := by
  norm_num [vacuum,side,energy,h]

def term (b d a e : ℝ) (u : Pair) := exp (-b*energy a e u.1 - d*energy a e u.2)

def total (b d : ℝ) :=
  (ns b * ns d + twisted b * twisted d) / 2 + periodic b * periodic d

variable {b d : ℝ}

theorem two_traces (hb : 0 < b) (hd : 0 < d) (a s e : ℝ) :
    HasSum (fun u : Pair => s^(u.1.card+u.2.card) * term b d a e u)
      (trace b a s e * trace d a s e) := by
  have h := states hb a s e
  have g := states hd a s e
  apply (h.mul g (summable_mul_of_summable_norm h.summable.norm g.summable.norm)).congr_fun
  intro u
  rw [term,sub_eq_add_neg,← neg_mul,exp_add,pow_add]
  ring

theorem even_trace (hb : 0 < b) (hd : 0 < d) :
    HasSum (term b d (1/2) (-1/48) ∘ (Subtype.val : ↥evenSector → Pair))
      ((ns b * ns d + twisted b * twisted d)/2) := by
  rw [hasSum_subtype_iff_indicator]
  apply (((two_traces hb hd (1/2) 1 (-1/48)).add
    (two_traces hb hd (1/2) (-1) (-1/48))).div_const 2).congr_fun
  intro u
  rw [one_pow,one_mul]
  rcases neg_one_pow_eq_or ℝ (u.1.card+u.2.card) with r | r
  · rw [Set.indicator_of_mem (show u ∈ evenSector from r),r]
    ring
  · have h : u ∉ evenSector := by
      change ¬ (-1:ℝ)^(u.1.card+u.2.card) = 1
      rw [r]
      norm_num
    rw [Set.indicator_of_notMem h,r]
    ring

theorem all_states (hb : 0 < b) (hd : 0 < d) :
    HasSum (weight left right b d) (total b d) := by
  apply HasSum.sum
  · exact even_trace hb hd
  change HasSum (fun u => term b d 1 (1/24) u) (trace b 1 1 (1/24) * trace d 1 1 (1/24))
  simpa only [one_pow,one_mul] using two_traces hb hd 1 1 (1/24)

theorem invariant (hb : 0 < b) (hd : 0 < d) : total b d = total (dual b) (dual d) := by
  have a : twisted b * twisted d = 2 * (periodic (dual b) * periodic (dual d)) := by
    rw [← exchange_periodic hb,← exchange_periodic hd,mul_mul_mul_comm,
      ← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [total,total,exchange_ns hb,exchange_ns hd,exchange_twisted hb,exchange_twisted hd,
    mul_mul_mul_comm (√2),← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),a]
  ring

def ising : Spectrum State (1/2) where
  p := left
  q := right
  positive := by norm_num
  floor u := ⟨floor_side _ u,floor_side _ u⟩
  vac := vacuum
  ground := ⟨ground_side _ rfl,ground_side _ rfl⟩
  finite _ _ hb hd := (all_states hb hd).summable
  modular _ _ hb hd := (all_states hb hd).tsum_eq.trans ((invariant hb hd).trans
    (all_states (dual_pos hb) (dual_pos hd)).tsum_eq.symm)

end
end Theory.ThermalCircle
