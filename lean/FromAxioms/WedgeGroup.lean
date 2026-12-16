import FromAxioms.WeylVacuum
import FromAxioms.CyclicFlow
import FromAxioms.ModularFlow

/-!
# The wedge modular group

The cyclic implementation of boosts is constructed from the real
one-particle covariance. Its analytic generator equals the positive
operator S* S of the full wedge von Neumann algebra.
-/

namespace FromAxioms.WedgeGroup
noncomputable section
open WedgeTest WedgeBoost WedgeCorrelation WeylVacuum ModularStrip
  ModularGraph ImaginaryTime Stone Complex
open scoped InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S : Spectrum} (V : Vacuum S E)

theorem implementation :
    ∃ U : Flow E, ∀ t f, U.U t (vector V f) = vector V (act (rapidity t) f) := by
  apply CyclicFlow.implement (fun t => act (rapidity t)) _ _ V.cyclic
  · intro t f g
    change ⟪vector V _,vector V _⟫_ℂ = ⟪vector V f,vector V g⟫_ℂ
    simp only [gram,overlap,invariant]
  · intro f g
    change Continuous (fun t => ⟪vector V f,vector V (act (rapidity t) g)⟫_ℂ)
    obtain ⟨F,h,l,_⟩ := ordered S f g
    simp_rw [gram,← l]
    exact h.cont.comp_continuous (show Continuous edge by unfold edge; fun_prop) left_mem
  · intro f
    simp [rapidity]
  intro t s f
  rw [← act_add]
  simp [rapidity,mul_add]

def U := (implementation V).choose

theorem vacuum_vector (t : ℝ) (f : Test) :
    (U V).U t (vector V f) = vector V (act (rapidity t) f) := (implementation V).choose_spec t f

theorem fixed (t : ℝ) : (U V).U t V.Ω = V.Ω := by
  simpa [vector,V.unit] using vacuum_vector V t 0

theorem invariant_graph (i : Test) (t : ℝ) :
    ((U V).U t (VacuumAlgebra.pair V.Ω (V.W i)).1,
     (U V).U t (VacuumAlgebra.pair V.Ω (V.W i)).2) ∈ graph (VacuumAlgebra.pair V.Ω ∘ V.W) := by
  have k := generator_mem (VacuumAlgebra.pair V.Ω ∘ V.W) (act (rapidity t) i)
  simp only [Function.comp_apply,VacuumAlgebra.pair,V.adj] at k ⊢
  rw [show (U V).U t (V.W i V.Ω) = _ from vacuum_vector V t i,
      show (U V).U t (V.W (-i) V.Ω) = _ from vacuum_vector V t (-i),act_neg]
  exact k

theorem generators (f g : Test) :
    KMS (U V) (VacuumAlgebra.pair V.Ω (V.W f)) (VacuumAlgebra.pair V.Ω (V.W g)) := by
  simp only [KMS,VacuumAlgebra.pair,V.adj]
  change Boundary (fun t => ⟪vector V f,(U V).U t (vector V g)⟫_ℂ)
    (fun t => ⟪(U V).U t (vector V (-g)),vector V (-f)⟫_ℂ)
  simp only [vacuum_vector,gram]
  exact ordered S f g

/-- Bisognano–Wichmann in analytic-generator form. -/
theorem modular_boost (x w : E) :
    VacuumAlgebra.modular V.Ω (algebra V) x w ↔ Imaginary (U V) x w := by
  rw [algebra,VacuumAlgebra.modular_eq]
  exact ModularFlow.identity (v := VacuumAlgebra.pair V.Ω ∘ V.W)
    V.cyclic (invariant_graph V) (generators V)

theorem all_pairs {A B : E →L[ℂ] E} (ha : A ∈ algebra V) (hb : B ∈ algebra V) :
    KMS (U V) (VacuumAlgebra.pair V.Ω A) (VacuumAlgebra.pair V.Ω B) :=
  ModularGraph.extend (VacuumAlgebra.pair V.Ω ∘ V.W) (generators V)
    (VacuumAlgebra.graph_mem (family V) V.Ω ha) (VacuumAlgebra.graph_mem (family V) V.Ω hb)

theorem zero_on_vacuum {A : E →L[ℂ] E} (ha : A ∈ algebra V) (h : A V.Ω = 0) :
    star A V.Ω = 0 := by
  apply TomitaGraph.separating (VacuumAlgebra.pair V.Ω ∘ V.W) (generators V)
  rw [← h]
  exact VacuumAlgebra.graph_mem (family V) V.Ω ha

theorem separating {A : E →L[ℂ] E} (ha : A ∈ algebra V) (h : A V.Ω = 0) : A = 0 := by
  have e := zero_on_vacuum V ha h
  have k (f : Test) : A (V.W f V.Ω) = 0 := by
    have hz := zero_on_vacuum V (mul_mem
      (VacuumAlgebra.gen (family V) (-f)) (star_mem ha))
      (by rw [mul_apply_eq_comp,e,map_zero])
    rwa [star_mul,star_star,V.adj,neg_neg,mul_apply_eq_comp] at hz
  have s := CyclicIsometry.full V.cyclic (S := LinearMap.ker A.toLinearMap)
    A.isClosed_ker k
  exact ContinuousLinearMap.ext fun x => (show x ∈ LinearMap.ker A.toLinearMap by
    rw [s]; exact Submodule.mem_top)

end
end FromAxioms.WedgeGroup
