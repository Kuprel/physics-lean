import Mathlib
import math.Irreducible

/-!
# A positive extension of data on exponential functions

Allow arbitrarily small positive times. Every compactly supported
function is dominated by some multiple of a single exponential.
The M. Riesz extension theorem can therefore be used directly on the
real line, with no assumption on a time-zero value.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped CompactlySupported Real
open CompactlySupportedContinuousMap

def Positive (F : ℝ → ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ (s : Finset ι) (t a : ι → ℝ), (∀ i ∈ s, 0 < t i) →
    (∀ E : ℝ, 0 ≤ E → 0 ≤ ∑ i ∈ s, a i * Real.exp (-t i * E)) →
      0 ≤ ∑ i ∈ s, a i * F (t i)

abbrev Time := Ioi (0:ℝ)
abbrev Combo := Time →₀ ℝ
abbrev Space := Combo × C_c(ℝ,ℝ)

def eval (F : ℝ → ℝ) : Combo →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun t : Time => F t)

def atEnergy (E : ℝ) := eval (fun t => Real.exp (-t * |E|))

def cone : PointedCone ℝ Space where
  carrier := {v | ∀ E, 0 ≤ atEnergy E v.1 + v.2 E}
  zero_mem' := by simp
  add_mem' := by
    intro x y h k E
    change 0 ≤ atEnergy E (x.1 + y.1) + (x.2 E + y.2 E)
    rw [map_add,add_add_add_comm]
    exact add_nonneg (h E) (k E)
  smul_mem' := by
    intro c x h E
    change 0 ≤ atEnergy E (c.val • x.1) + c.val * x.2 E
    rw [map_smul,smul_eq_mul,← mul_add]
    exact mul_nonneg c.val_nonneg (h E)

def domain : Submodule ℝ Space := LinearMap.ker (LinearMap.snd ℝ Combo C_c(ℝ,ℝ))

def part (F : ℝ → ℝ) : Space →ₗ.[ℝ] ℝ :=
  ⟨domain,((eval F).comp (LinearMap.fst ℝ Combo C_c(ℝ,ℝ))).domRestrict domain⟩

def term (t : Time) (c : ℝ) : Combo := Finsupp.single t c

theorem term_eq (F : ℝ → ℝ) (t : Time) (c : ℝ) : eval F (term t c) = c * F t := by
  simp only [eval,term,Finsupp.linearCombination_single,smul_eq_mul]

theorem positive_part {F : ℝ → ℝ} (p : Positive F)
    (v : (part F).domain) (h : v.val ∈ cone) : 0 ≤ part F v := by
  have z : v.val.2 = 0 := v.property
  let b := v.val.1
  change 0 ≤ eval F b
  apply p b.support (fun t => t.val) b (fun i _ => i.property)
  intro E e
  have u := h E
  rw [z] at u
  change 0 ≤ atEnergy E b + 0 at u
  rw [add_zero,atEnergy,abs_of_nonneg e] at u
  exact u

theorem dominates (g : C_c(ℝ,ℝ)) :
    ∃ c : ℝ, ∀ E : ℝ, 0 ≤ c * Real.exp (-1 * |E|) + g E := by
  have k : HasCompactSupport (fun E => g E * Real.exp |E|) := g.hasCompactSupport.mul_right
  obtain ⟨c,b⟩ := k.exists_bound_of_continuous (by fun_prop)
  refine ⟨c,fun E => ?_⟩
  have a := (neg_le_abs (g E * Real.exp |E|)).trans (b E)
  rw [neg_one_mul,Real.exp_neg,← div_eq_mul_inv,← neg_le_iff_add_nonneg,
    le_div_iff₀ (Real.exp_pos _),neg_mul]
  exact a

theorem covers (F : ℝ → ℝ) (v : Space) :
    ∃ x : (part F).domain, x.val + v ∈ cone := by
  obtain ⟨c,b⟩ := dominates v.2
  let t : Time := ⟨1,mem_Ioi.mpr zero_lt_one⟩
  refine ⟨⟨(term t c - v.1,0),rfl⟩,fun E => ?_⟩
  change 0 ≤ atEnergy E (term t c - v.1 + v.1) + (0 + v.2 E)
  rw [sub_add_cancel,zero_add,atEnergy,term_eq]
  exact b E

theorem extension {F : ℝ → ℝ} (p : Positive F) :
    ∃ L : Space →ₗ[ℝ] ℝ, (∀ b : Combo, L (b,0) = eval F b) ∧ ∀ x ∈ cone, 0 ≤ L x := by
  obtain ⟨L,g,k⟩ := riesz_extension cone (part F) (positive_part p) (covers F)
  exact ⟨L,fun b => g ⟨(b,0),rfl⟩,k⟩

end
end Theory.LaplaceTests
