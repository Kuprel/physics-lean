import math.ChargeComponents

/-!
# Successive ratios read the first positive energy

Take differences before forming the ratios. The vacuum contribution
is arbitrary. Strict positivity follows if some scaled sequence has
a positive increment.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open MassLaplace LaplaceTests

def rawDrop (F : ℝ → ℝ) (n : ℕ) := observations F n - observations F (n+1)

def localRate (F : ℝ → ℝ) (n : ℕ) := log (rawDrop F n / rawDrop F (n+1))

def dropRate (F : ℝ → ℝ) := ⨅ n, localRate F n

variable {F : ℝ → ℝ} {m : ℝ} {n : ℕ}

theorem anti_zero (p : Positive F) : Antitone (scaledDrop 0 F) := by
  obtain ⟨μ,r⟩ := represent p
  exact scaled_limit r (by rw [Ioo_self,measure_empty])

theorem drop_zero (F : ℝ → ℝ) (n : ℕ) : scaledDrop 0 F n = rawDrop F n := by
  rw [scaledDrop,defect,zero_mul,exp_zero,one_mul]
  rfl

theorem drop_pos (p : Positive F) (q : ∃ x, ¬Antitone (scaledDrop x F)) (n : ℕ) :
    0 < rawDrop F n := by
  by_contra! v
  obtain ⟨a,h⟩ := q
  apply h
  refine convex_frequent (scaled_convex p a) (C:=0) (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop n] with i e
  have b := anti_zero p e
  rw [drop_zero,drop_zero] at b
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (b.trans v)

structure Varies (F : ℝ → ℝ) : Prop where
  law : Positive F
  pos : ∀ n, 0 < rawDrop F n

theorem Varies.step (v : Varies F) :
    m ≤ localRate F n ↔ scaledDrop m F (n+1) ≤ scaledDrop m F n := by
  rw [localRate,le_log_iff_exp_le (div_pos (v.pos _) (v.pos _)),le_div_iff₀ (v.pos _),
    ← mul_le_mul_iff_right₀ (exp_pos (m*(n+1:ℝ))),← mul_assoc,← exp_add,
    show m*(n+1:ℝ)+m = m*(↑(n+1:ℕ)+1:ℝ) by rw [Nat.cast_succ]; ring]
  rfl

theorem Varies.decreasing (v : Varies F) : Antitone (localRate F) := by
  apply antitone_nat_of_succ_le
  intro n
  apply v.step.mpr
  exact sub_nonpos.mp ((scaled_convex v.law (localRate F (n+1)) (Nat.le_succ n)).trans
    (sub_nonpos.mpr (v.step.mp le_rfl)))

theorem Varies.nonnegative (v : Varies F) (n : ℕ) : 0 ≤ localRate F n :=
  v.step.mpr (anti_zero v.law (Nat.le_succ _))

theorem Varies.bound (v : Varies F) : BddBelow (range (localRate F)) :=
  ⟨0,by rintro _ ⟨n,rfl⟩; exact v.nonnegative n⟩

theorem Varies.tends (v : Varies F) : Tendsto (localRate F) atTop (𝓝 (dropRate F)) :=
  tendsto_atTop_ciInf v.decreasing v.bound

theorem Varies.iff (v : Varies F) :
    m ≤ dropRate F ↔ Antitone (scaledDrop m F) := by
  refine ⟨fun h => antitone_nat_of_succ_le (fun i => v.step.mp ?_),
    fun h => le_ciInf fun i => v.step.mpr (h (Nat.le_succ i))⟩
  exact h.trans (ciInf_le v.bound i)

theorem Varies.edge (v : Varies F) {μ : Measure ℝ} (r : Represents F μ) :
    μ (Ioo 0 m) = 0 ↔ m ≤ dropRate F :=
  (Iff.intro (scaled_limit r) (scaled_gap r)).trans v.iff.symm

end
end Theory.ChargeDecay
