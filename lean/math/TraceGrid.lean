import math.TraceBounds
import math.LaplaceClosure

/-!
# Energy positivity of arbitrary finite clouds of point probes

First add the probes as test functions and then take the common
shrinking limit. The energy test may have signed coefficients.
-/
namespace Theory.TraceHeat
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped SchwartzMap
open LaplaceTests
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K : ℝ → X × X → ℝ} {m : ℝ}

theorem Data.positive (h : Data K m) (x : 𝓢(X,ℝ)) : Positive (reading K x) := by
  obtain ⟨ν,i,p,_,e⟩ := h.spectrum x
  have a := p.mono fun _ b => b.le
  have b : Represents (reading K x) ν := ⟨a,fun _ r => finite a r.le,e⟩
  exact b.positive

theorem Data.diagonal (h : Data K m) (x : X) : Positive (fun t => K t (x,x)) :=
  LaplaceTests.limit (l := atTop) (f := fun n => reading K (probe x n))
    (Eventually.of_forall fun n => h.positive (probe x n))
    (fun _ p => sharp (h.regular _ p) x x)

variable {ι : Type} {V : X × X → ℝ}

theorem Bounded.sum (h : Bounded V) (s : Finset ι) (f : ι → 𝓢(X,ℝ)) :
    pair V (∑ i ∈ s, f i) (∑ i ∈ s, f i) = ∑ i ∈ s, ∑ j ∈ s, pair V (f i) (f j) := by
  have a (i) : Integrable (fun z : X × X => ∑ j ∈ s, V z * (f i z.1 * f j z.2)) :=
    integrable_finsetSum _ fun _ _ => h.integrable _ _
  have e (i) : (∑ j ∈ s, pair V (f i) (f j)) =
      ∫ z : X × X, ∑ j ∈ s, V z * (f i z.1 * f j z.2) :=
    (integral_finsetSum _ (fun j _ => h.integrable (f i) (f j))).symm
  simp_rw [e]
  rw [← integral_finsetSum _ (fun i _ => a i)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [sum_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem Data.grid (h : Data K m) (s : Finset ι) (x : ι → X) :
    Positive (fun t => ∑ i ∈ s, ∑ j ∈ s, K t (x i,x j)) := by
  apply LaplaceTests.limit (f := fun n : ℕ => reading K (∑ i ∈ s, probe (x i) n))
    (l := atTop) (Eventually.of_forall fun _ => h.positive _)
  intro t p
  have u := h.regular _ p
  simp_rw [reading,u.sum]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => sharp u (x i) (x j)

end
end Theory.TraceHeat
