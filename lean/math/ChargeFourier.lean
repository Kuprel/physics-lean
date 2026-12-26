import math.ChargeSectors
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A finite Fourier grid separating all charges in the U31 window

The grid is independent of the BPS spectrum. For a radius at most
one, reduction of each doubled charge modulo 10N²+1 is injective on
the box. No primality assumption on this period is needed.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges
open scoped Classical

def period (N : ℕ) := 10*N^2 + 1

instance period_ne (N : ℕ) : NeZero (period N) := ⟨by unfold period; omega⟩

abbrev Grid (N : ℕ) := Fin 5 → ZMod (period N)

theorem grid_card (N : ℕ) : Fintype.card (Grid N) = cost N := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rfl

theorem cost_pos (N : ℕ) : 0 < cost N := by unfold cost; positivity

variable {N : ℕ} {q r : QuantumNumbers}

def wave (x : Grid N) (q : QuantumNumbers) :=
  ∏ i, ZMod.stdAddChar (x i * (q i : ZMod (period N)))

theorem wave_norm (x : Grid N) (q : QuantumNumbers) : ‖wave x q‖ = 1 := by
  simp [wave,norm_prod,ZMod.stdAddChar_apply,Circle.norm_coe]

theorem wave_pair (x : Grid N) (q r : QuantumNumbers) :
    wave x q * wave x (-r) = wave x (q-r) := by
  simp only [wave,← Finset.prod_mul_distrib,← AddChar.map_add_eq_mul,
    Pi.sub_apply,Pi.neg_apply,Int.cast_neg,Int.cast_sub,mul_neg,mul_sub]
  simp only [sub_eq_add_neg]

theorem no_alias (p : q ∈ box N) (s : r ∈ box N) (i : Fin 5)
    (e : ((q-r) i : ZMod (period N)) = 0) : q i = r i := by
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp p i)
  obtain ⟨v,w⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp s i)
  rw [Pi.sub_apply,ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e
  rw [Int.natAbs_natCast,period]
  have h : (10*N^2 : ℕ) = (10*(N:ℤ)^2 : ℤ) := by push_cast; rfl
  omega

theorem wave_sum (p : q ∈ box N) (s : r ∈ box N) :
    ∑ x : Grid N, wave x q * wave x (-r) = if q = r then (cost N:ℂ) else 0 := by
  simp only [wave_pair]
  by_cases e : q = r
  · rw [ite_eq_left e,e]
    simp [wave]
    simp [cost,period]
  rw [ite_eq_right e]
  unfold wave
  rw [← Fintype.prod_sum (κ := fun _ : Fin 5 => ZMod (period N))
    (fun i j => ZMod.stdAddChar (j * ((q-r) i : ZMod (period N))))]
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ite_eq_right (mt (no_alias p s i) h),Nat.cast_zero]

end
end Theory.ChargeGrowth
