import math.ResetInfinite
import math.ResetExperiment

/-!
# The reset experiment on one algebra for the whole null line

Apply the same auxiliary-mode gate to the same vacuum for every
detector and stress probe. The two outgoing functionals are
normalized and positive on the entire algebra. The point-split
stress of their mixture drives the first-order focusing equation.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap
open Family (continuum full_vacuum)
open NullSlab

def outgoing (f : H) (b : Bool) : continuum.A →ₗ[ℂ] ℂ where
  toFun Z := continuum.ω (reset (lowerOp continuum f) b Z)
  map_add' X Y := by
    cases b <;> simp [reset,erase,mul_add,add_mul,map_add] <;> abel
  map_smul' z X := by
    cases b <;> simp [reset,erase,mul_add]

def measured (f : H) (b : Bool) : Form := fun u v =>
  outgoing f b (continuum.create v * lowerOp continuum u)

def averaged (f : H) : Form := fun u v =>
  (measured f false u v + measured f true u v)/2

theorem whole (f : H) (hn : ⟪f,f⟫_ℂ = 1) : Realization f univ continuum := by
  have hm := full_vacuum.mode (mem_univ f) hn
  refine ⟨?_,hm,dilation hm,fun b => ?_,reduced_positive (M := continuum) hm,
    fun b u _ v _ => full_vacuum.output (mem_univ f) hn (mem_univ _) (mem_univ _) b,
    fun b => ?_⟩
  · simp only [tests,univ_union,insert_eq_of_mem (mem_univ f)]
    exact full_vacuum
  · rw [hm.unital,continuum.unit]
  · rw [effect hm,map_smul,continuum.unit,smul_eq_mul,mul_one,table_eq f hn]
    rfl

theorem measured_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) (b : Bool) :
    measured f b = prepared f b :=
  funext fun u => funext fun v => (whole f hn).correlations b u (mem_univ _) v (mem_univ _)

theorem averaged_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) : averaged f = mixture f := by
  unfold averaged mixture
  rw [measured_eq f hn,measured_eq f hn]

def outside (u : H) := ∀ᵐ s ∂volume, s ∈ Icc (0:ℝ) 1 → u s = 0

end
end Theory.LocalReset
