import math.ThermalIsing

/-!
# Conversion to even, nonempty mode sets

We want a count at fixed energy. Retain every occupation above 1,
use the two bottom levels to ensure even parity and nonemptiness,
and record two bits. Every such set has integral excitation energy.
The energy increase is uniformly bounded, also for periodic input.
-/
namespace Theory.ThermalCircle.Exact
noncomputable section
set_option autoImplicit false
open Finset

def tail (s : Modes) := (s.erase 0).erase 1
def bits (s : Modes) := (decide (0 ∈ s),decide (1 ∈ s))
def pack (s : Modes) :=
  if Even (tail s).card then insert 0 (insert 1 (tail s)) else insert 0 (tail s)

def cost (s : Modes) := (∑ i ∈ s, i) + s.card/2

theorem complete (s : Modes) : (pack s).Nonempty ∧ Even (pack s).card := by
  have a : 0 ∉ tail s := by simp [tail]
  have b : 1 ∉ tail s := by simp [tail]
  unfold pack
  split_ifs with e
  · rw [card_insert_of_notMem (by simp [a]),card_insert_of_notMem b]
    exact ⟨⟨0,mem_insert_self ..⟩,e.add (by decide : Even 2)⟩
  rw [card_insert_of_notMem a]
  rw [Nat.even_iff] at e
  exact ⟨⟨0,mem_insert_self ..⟩,Nat.even_iff.mpr (by omega)⟩

theorem retain (s : Modes) (i : ℕ) (hi : 2 ≤ i) : i ∈ pack s ↔ i ∈ s := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  unfold pack
  split_ifs <;> simp [tail,h0,h1]

theorem recover {s t : Modes} (e : pack s = pack t) (u : bits s = bits t) : s = t := by
  simp [bits,Prod.mk.injEq] at u
  ext i
  by_cases h : 2 ≤ i
  · rw [← retain s i h,← retain t i h,e]
  interval_cases i
  · exact u.1
  exact u.2

theorem cost_real {s : Modes} (hs : Even s.card) :
    (cost s : ℝ) = ∑ i ∈ s, ((i:ℝ)+1/2) := by
  have hc : (↑(s.card/2):ℝ)*2 = (s.card:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.mp hs)
  rw [cost,sum_add_distrib,sum_const,nsmul_eq_mul]
  push_cast
  linarith

theorem length_bound (s : Modes) :
    (cost (pack s) : ℝ) ≤ (∑ i ∈ s, ((i:ℝ)+1/2)) + 2 := by
  have a : 0 ∉ tail s := by simp [tail]
  have b : 1 ∉ tail s := by simp [tail]
  have h : (∑ i ∈ tail s, ((i:ℝ)+1/2)) ≤ ∑ i ∈ s, ((i:ℝ)+1/2) := by
    apply sum_le_sum_of_subset_of_nonneg ((erase_subset 1 (s.erase 0)).trans (erase_subset 0 s))
    intros
    positivity
  rw [cost_real (complete s).2,pack]
  split_ifs
  · rw [sum_insert (by simp [a]),sum_insert b]
    push_cast
    linarith
  rw [sum_insert a]
  push_cast
  linarith

def raw : State → Pair
  | .inl u => u.val
  | .inr u => u

def periodicBit : State → Bool
  | .inl _ => false
  | .inr _ => true

abbrev Tag := Bool × (Bool × Bool) × (Bool × Bool)
def tag (u : State) : Tag := (periodicBit u,bits (raw u).1,bits (raw u).2)

theorem restore {u v : State} (h : tag u = tag v)
    (a : pack (raw u).1 = pack (raw v).1) (b : pack (raw u).2 = pack (raw v).2) : u = v := by
  simp only [tag,Prod.mk.injEq] at h
  have z := Prod.ext (recover a h.2.1) (recover b h.2.2)
  cases u <;> cases v <;> simp_all [periodicBit,raw,Subtype.ext_iff]

theorem bound (f : Pair → Modes) (u : State) :
    (cost (pack (f (raw u))) : ℝ) ≤ side f u + 3 := by
  have a := length_bound (f (raw u))
  have b : (∑ i ∈ f (raw u), ((i:ℝ)+1/2)) ≤ ∑ i ∈ f (raw u), ((i:ℝ)+1) :=
    sum_le_sum fun _ _ => by linarith
  cases u <;> simp only [raw,side,energy] at * <;> linarith

end
end Theory.ThermalCircle.Exact
