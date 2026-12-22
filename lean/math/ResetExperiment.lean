import math.ResetBilinear

/-!
# One experiment determines both the information and the area

The two output covariances give the probabilities of the occupation
test. Their average provides the stress in the focusing equation.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap
open Fano NullSlab

def detector (f : H) (Q : Form) : ℝ := 1/4 + (Q f f).re / 2

def table (f : H) (b y : Bool) : ℝ :=
  let p := detector f (prepared f b)
  if y then p else 1-p

def actualError (f : H) := error (uniform Bool) (table f) id
def actualInfo (f : H) := information (uniform Bool) (table f)

theorem table_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) : table f = response := by
  funext b y
  cases b <;> cases y <;> norm_num [table,detector,occupied f hn,response,click]

theorem unaffected (f u v : H) (hu : ⟪f,u⟫_ℂ = 0) (hv : ⟪f,v⟫_ℂ = 0) (b : Bool) :
    prepared f b u v = vacuumPair u v := by
  simp [prepared,rest,hu,hv]

structure Realization (f : H) (S : Set H) (M : Rep) : Prop where
  ground : VacuumOn M (tests f S)
  mode : Mode (lowerOp M f)
  gate : ∀ b, star (swapGate (lowerOp M f)) * swapGate (lowerOp M f) = 1 ∧
    swapGate (lowerOp M f) * star (swapGate (lowerOp M f)) = 1 ∧
    reduced (lowerOp M f) b = reset (lowerOp M f) b
  normalized : ∀ b, M.ω (reset (lowerOp M f) b 1) = 1
  positive : ∀ b Z, ∃ t : ℝ, 0 ≤ t ∧ M.ω (reset (lowerOp M f) b (star Z * Z)) = t
  correlations : ∀ b, ∀ u ∈ S, ∀ v ∈ S,
    M.ω (reset (lowerOp M f) b (M.create v * lowerOp M u)) = prepared f b u v
  read : ∀ b, M.ω (reset (lowerOp M f) b ((1/4:ℂ) • 1 +
    (1/2:ℂ) • (star (lowerOp M f) * lowerOp M f))) = (table f b true : ℂ)

theorem realize (f : H) (hn : ⟪f,f⟫_ℂ = 1) (S : Set H) (hs : S.Finite) :
    ∃ M : Rep, Realization f S M := by
  obtain ⟨M,hv,hm,h⟩ := simultaneous f hn S hs
  refine ⟨M,hv,hm,dilation hm,fun b => ?_,fun b => (h b).2.1,fun b => (h b).2.2,fun b => ?_⟩
  · rw [(h b).1,M.unit]
  · rw [effect hm,map_smul,M.unit,smul_eq_mul,mul_one,table_eq f hn]
    rfl

end
end Theory.LocalReset
