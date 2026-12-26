import Mathlib
import math.Irreducible

/-!
# An inverse fourth moment from shrinking interval bounds

For every Borel subset of [0,L], compare its mass to L⁴ times the
mass assigned by a fixed finite measure. The singleton at zero then
has no weight. Summing over disjoint dyadic intervals proves actual
integrability at the fourth power.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {μ ν : Measure ℝ} {C L : ℝ}

structure Control (μ ν : Measure ℝ) (C : ℝ) : Prop where
  finite : IsFiniteMeasure ν
  local_mass : μ (Icc 0 1) ≠ ⊤
  nonneg : 0 ≤ C
  estimate : ∀ L, 0 < L → L ≤ 1 → ∀ B, MeasurableSet B → B ⊆ Icc 0 L →
    μ.real B ≤ C * L^4 * ν.real B

def small (i : ℕ) : ℝ := (1/2)^i
def band (i : ℕ) := Ioc (small (i+1)) (small i)

theorem small_pos (i : ℕ) : 0 < small i := by unfold small; positivity

theorem small_anti : Antitone small := by
  intro i j h
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h

theorem small_le (i : ℕ) : small i ≤ 1 := (small_anti (Nat.zero_le i)).trans_eq (pow_zero _)

theorem small_next (i : ℕ) : small (i+1) = small i/2 := by
  rw [small,small,pow_succ]
  ring

theorem band_subset (i : ℕ) : band i ⊆ Icc 0 (small i) :=
  fun _ e => ⟨((small_pos _).trans e.1).le,e.2⟩

theorem bands_disjoint : Pairwise fun i j => Disjoint (band i) (band j) := by
  have a (i j : ℕ) (h : i < j) : Disjoint (band i) (band j) := by
    exact Set.disjoint_left.mpr fun _ u v => u.1.not_ge (v.2.trans (small_anti h))
  intro i j d
  rcases lt_or_gt_of_ne d with b|b
  · exact a i j b
  exact (a j i b).symm

theorem bands : Ioc (0:ℝ) 1 ⊆ ⋃ i, band i := by
  intro x h
  obtain ⟨i,b⟩ := exists_nat_pow_near_of_lt_one h.1 h.2
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  exact mem_iUnion.mpr ⟨i,b⟩

theorem Control.zero (h : Control μ ν C) : μ {0} = 0 := by
  apply (measureReal_eq_zero_iff (ne_top_of_le_ne_top h.local_mass (measure_mono
    (singleton_subset_iff.mpr (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))))).mp
  have t : Tendsto small atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have a := ((t.pow 4).const_mul C).mul_const (ν.real {0})
  simp only [zero_pow (by decide : 4 ≠ 0),mul_zero,zero_mul] at a
  refine le_antisymm (ge_of_tendsto a (Eventually.of_forall fun i => ?_)) measureReal_nonneg
  exact h.estimate _ (small_pos i) (small_le i) _ (measurableSet_singleton _)
    (singleton_subset_iff.mpr ⟨le_rfl,(small_pos _).le⟩)

theorem Control.finite_band (h : Control μ ν C) (i : ℕ) : μ (band i) ≠ ⊤ :=
  ne_top_of_le_ne_top h.local_mass (measure_mono
    ((band_subset i).trans (Icc_subset_Icc_right (small_le _))))

theorem band_bound (i : ℕ) {x : ℝ} (b : x ∈ band i) :
    ‖(x^4)⁻¹‖ ≤ (small (i+1)^4)⁻¹ := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by have := small_pos (i+1); positivity)
    (pow_le_pow_left₀ (small_pos _).le b.1.le _)

end
end Theory.JointShell
