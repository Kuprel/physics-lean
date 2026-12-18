import math.ProductLimits
import math.ConditionalSlices

namespace Theory.ProductLimits
open StateCount Apart Products TestCones FiniteMixtures Set Filter
open scoped Topology TensorProduct
noncomputable section

variable {A B P : StateCount.System} (T : LocalTomography A B P)
  (D : TestsFor A) (R : TestsFor B)

variable {T D R}

/-- The marginal can be approached from inside its own face. -/
theorem nonneg_on_product {a : A.Space} {b : B.Space} (ha : a ∈ base D.weight)
    (hy : b ∈ base R.weight)
    (hc : Conditions T D.weight D.tests)
    (L : Module.Dual ℝ (A.Space ⊗[ℝ] B.Space))
    (ht : ∀ y ∈ part R.weight b, ∃ z, Marginals T D.weight R.weight D.tests a y z ∧
      0 ≤ L (T.table z)) : 0 ≤ L (a ⊗ₜ[ℝ] b) := by
  let C := coords B.Space
  let F := L ∘ₗ TensorProduct.mk ℝ A.Space B.Space a ∘ₗ C.symm.toLinearMap
  let H := hull R.weight b
  have hconv : Convex ℝ H :=
    (((base_convex R.weight).inter (ideal b).convex).linear_image C.toLinearMap).closure
  have hpos : H.extremePoints ℝ ⊆ {y | 0 ≤ F y} := by
    intro u hu
    obtain ⟨y,rfl⟩ := C.surjective u
    obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp hu.1
    choose s hs he using hv
    choose z hz hz' using fun i => ht _ (hs i)
    have hlim : Tendsto (fun i => C (s i)) atTop (𝓝 (C y)) := by
      rwa [show (fun i => C (s i)) = v from funext he]
    have hread (e) (he : e ∈ D.tests) :
        Tendsto (fun i => C (slice (T.table (z i)) e)) atTop
          (𝓝 (C (slice (a ⊗ₜ[ℝ] y) e))) := by
      let f := D.total - e
      have hf := D.complement _ he
      rw [slice_product]
      exact split_limit R (D.valid _ he _ ha.1) (D.valid _ hf _ ha.1)
        (by rw [LinearMap.sub_apply,add_sub_cancel]; exact ha.2) hs
        (fun i => (hc _ (hz i).1 e he).1) (fun i => (hc _ (hz i).1 e he).2)
        (fun i => (hz i).2.1 _ he) (fun i => (hz i).2.1 _ hf)
        (fun i => by rw [← map_add,add_sub_cancel]; exact (hz i).2.2) hu hlim
    change 0 ≤ L (a ⊗ₜ[ℝ] C.symm (C y))
    rw [C.symm_apply_apply]
    exact ge_of_tendsto' (dual_limit D (t := fun i => T.table (z i)) hread L) hz'
  have hh := closure_minimal (convexHull_min hpos
    ((convex_Ici (0 : ℝ)).linear_preimage F))
    (isClosed_le continuous_const F.continuous_of_finiteDimensional)
  rw [closure_convexHull_extremePoints (compact R b) hconv] at hh
  have hb : C b ∈ H := subset_closure ⟨b,⟨hy,self_ideal hy.1⟩,rfl⟩
  have h : 0 ≤ L (a ⊗ₜ[ℝ] C.symm (C b)) := hh hb
  rwa [C.symm_apply_apply] at h
end
end Theory.ProductLimits
