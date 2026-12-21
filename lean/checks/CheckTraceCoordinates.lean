import checks.CheckTraceHeat

/-!
# Two spacetime arguments with the product measure

The product of the individual spacetime volumes is exactly the
volume in the joint configuration space.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

def points (z : Spacetime × Spacetime) : Points 2 :=
  WithLp.toLp 2 ![z.1,z.2]

theorem first (z : Spacetime × Spacetime) : points z 0 = z.1 := rfl
theorem last (z : Spacetime × Spacetime) : points z 1 = z.2 := rfl

def unpack : Points 2 ≃ₗ[ℝ] Spacetime × Spacetime where
  toFun x := (x 0,x 1)
  invFun := points
  left_inv x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  right_inv z := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def split : Points 2 ≃ₗᵢ[ℝ] WithLp 2 (Spacetime × Spacetime) :=
  { unpack.trans (WithLp.linearEquiv 2 ℝ _).symm with
    norm_map' := fun x => by
      change ‖WithLp.toLp 2 (x 0,x 1)‖ = ‖x‖
      rw [WithLp.prod_norm_eq_of_L2]
      change Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) = ‖x‖
      rw [← Fin.sum_univ_two (fun i => ‖x i‖ ^ 2),← PiLp.norm_sq_eq_of_L2,
        Real.sqrt_sq (norm_nonneg _)] }

def coordinates : Points 2 ≃ᵐ Spacetime × Spacetime :=
  split.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

theorem preserves : MeasurePreserving coordinates volume volume :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Spacetime Spacetime).comp
    split.measurePreserving

theorem continuous_points : Continuous points := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => Spacetime)).comp
    (f := fun z : Spacetime × Spacetime => ![z.1,z.2])
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  exact continuous_snd

theorem integrate (F : Points 2 → ℂ) :
    (∫ x, F x) = ∫ z : Spacetime × Spacetime, F (points z) :=
  (preserves.symm.integral_comp' F).symm

def complexify (f : 𝓢(Spacetime,ℝ)) : YangMills.TestFunction :=
  SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f

theorem complexify_eq (f : 𝓢(Spacetime,ℝ)) (x : Spacetime) :
    complexify f x = (f x : ℂ) := rfl

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.points
#print axioms WilsonPublicCheck.Trace.first
#print axioms WilsonPublicCheck.Trace.last
#print axioms WilsonPublicCheck.Trace.unpack
#print axioms WilsonPublicCheck.Trace.split
#print axioms WilsonPublicCheck.Trace.coordinates
#print axioms WilsonPublicCheck.Trace.preserves
#print axioms WilsonPublicCheck.Trace.continuous_points
#print axioms WilsonPublicCheck.Trace.integrate
#print axioms WilsonPublicCheck.Trace.complexify
#print axioms WilsonPublicCheck.Trace.complexify_eq
