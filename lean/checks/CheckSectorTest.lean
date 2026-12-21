import checks.CheckGapPhaseHeat

/-!
# One-point time-zero boundary in every vacuum sector

With a single insertion the zero height is strictly ordered. Its
continuation at real arguments gives the vacuum expectation with
no limit in the height.
-/
namespace WilsonPublicCheck.Sector
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Charge (phase)
open Trace (complexify complexify_eq)
variable (P : Phases T) (i : T.Character)

def single : Spacetime ≃L[ℝ] Points 1 :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => Spacetime)).symm

def realTest (f : 𝓢(Points 1,ℝ)) :=
  complexify (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ single f)

theorem test_value (f : 𝓢(Points 1,ℝ)) (x : Points 1) :
    tensorTest (fun _ : Fin 1 => realTest f) x = (f x : ℂ) := by
  rw [tensorTest,Fin.prod_univ_one]
  change (f (single (single.symm x)) : ℂ) = _
  rw [single.apply_symm_apply]

theorem fixed_test (f : 𝓢(Points 1,ℝ)) : conjugateTest (realTest f) = realTest f := by
  apply SchwartzMap.ext
  intro x
  change star (realTest f x) = _
  simp [realTest,complexify_eq]

theorem one_order (f : Fin 1 → ℝ) : StrictMono f :=
  fun _ _ h => False.elim (ne_of_lt h (Subsingleton.elim _ _))

def one (l : T.labels.carrier) (x : Points 1) :=
  (P.source i).wave 1 (complexShift 1 0 x) (spatialPoints x) (fun _ => l)

theorem one_regular (h : T.Reconstructed) (l : T.labels.carrier) : Continuous (one P i l) := by
  obtain ⟨b,rfl⟩ := h.covers l
  obtain ⟨w,e⟩ := h.represents b
  have a := (Sparse.ray_law P i (fun _ : Fin 1 => w) _ (one_order 0)).regular 1 zero_lt_one
  have j : (fun _ : Fin 1 => T.toLabel b.1 b.2) = Sparse.fields T (fun _ : Fin 1 => w) :=
    funext fun _ => (congrArg (fun z : T.Tag => T.toLabel z.1 z.2) e).symm
  unfold one
  rw [j]
  exact a

theorem tested (l : T.labels.carrier) (f : 𝓢(Points 1,ℝ)) :
    (∫ x, one P i l x * (f x : ℂ)) = (phase P i).fields.vacuumExpectation
      (fun _ : Fin 1 => l) (fun _ => realTest f) := by
  obtain ⟨q,e,a⟩ := (P.source i).tensor 1 (fun _ => l) (fun _ => realTest f)
  rw [← a]
  have b := (P.source i).boundary 1 (fun _ => l) _ (one_order 0) q
  exact tendsto_nhds_unique (tendsto_const_nhds (f:=𝓝[>] (0:ℝ))) (b.congr fun r => by
    apply integral_congr_ae
    filter_upwards with x
    have u : complexShift r (0:Fin 1 → ℝ) x = complexShift 1 0 x := by
      funext j
      simp [complexShift]
    rw [e,test_value,u]
    rfl)

theorem real_mean (l : T.labels.carrier) (a : (phase P i).adjointLabel l = l)
    (f : 𝓢(Points 1,ℝ)) : star (∫ x, one P i l x * (f x : ℂ)) =
      ∫ x, one P i l x * (f x : ℂ) := by
  rw [tested]
  let A := phase P i
  let v := A.fields.vacuum
  change starRingEnd ℂ ⟪v.val,(A.fields.field l (realTest f) v).val⟫_ℂ = _
  rw [inner_conj_symm,(P.source i).axioms.w1.adjoint,fixed_test,a]
  rfl

end
end WilsonPublicCheck.Sector

#print axioms WilsonPublicCheck.Sector.single
#print axioms WilsonPublicCheck.Sector.realTest
#print axioms WilsonPublicCheck.Sector.test_value
#print axioms WilsonPublicCheck.Sector.fixed_test
#print axioms WilsonPublicCheck.Sector.one_order
#print axioms WilsonPublicCheck.Sector.one
#print axioms WilsonPublicCheck.Sector.one_regular
#print axioms WilsonPublicCheck.Sector.tested
#print axioms WilsonPublicCheck.Sector.real_mean
