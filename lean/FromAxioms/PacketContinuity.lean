import FromAxioms.KillingReadings

/-!
# Strong continuity of a real scalar field in every smearing

The cyclic vector is not the only vector on which the response varies
continuously. Along the line through any real source, the Weyl operators
form a strongly continuous unitary group on the entire Hilbert space.
-/
namespace FromAxioms.PacketContinuity
noncomputable section
open SourceNode KillingReadings
open scoped InnerProductSpace ComplexConjugate

variable {F R : Type*} [AddCommGroup F] [Module ℝ F]
  {D : KillingReadings.Lab F R} (test : A19.horizonPackets D)
variable (v : GaussianReadings.State (KillingReadings.covariance test))

theorem real_diagonal (f : F) : ((KillingReadings.covariance test) f f).im = 0 := by
  have e := congrArg Complex.im (hermitian test f f)
  rw [Complex.conj_im] at e
  linarith

theorem second (t : ℝ) (f g : F) : (KillingReadings.covariance test) f (t • g) = t • (KillingReadings.covariance test) f g := by
  rw [hermitian test _ f,rescale,hermitian test f g]
  simp [Complex.real_smul]

theorem undo (f : F) (x : v.E) : v.W (-f) (v.W f x) = x := by
  rw [← mul_apply_eq_comp,v.law,neg_add_cancel,v.unit]
  simp [real_diagonal]

def unitary (f : F) : v.E ≃ₗᵢ[ℂ] v.E where
  toFun := v.W f
  invFun := v.W (-f)
  left_inv := undo test v f
  right_inv x := by simpa only [neg_neg] using undo test v (-f) x
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    change ‖v.W f x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      v.adj,undo]

theorem action (f g : F) :
    v.W f (vector test v g) =
      Complex.exp (-Complex.I * ((KillingReadings.covariance test) f g).im) • vector test v (f+g) := by
  unfold vector
  rw [← mul_apply_eq_comp,v.law,smul_apply]

theorem strong (f : F) (x : v.E) : Continuous (fun t : ℝ => v.W (t • f) x) := by
  refine CyclicFlow.strong (fun t => unitary test v (t • f)) v.total ?_ x
  intro s i j
  change Continuous (fun t : ℝ => ⟪v.W (s • f) (vector test v i),
    v.W (t • f) (vector test v j)⟫_ℂ)
  simp only [action,inner_smul_left,inner_smul_right,KillingReadings.gram,WeylConstruction.kernel,
    map_add,AddMonoidHom.add_apply,rescale,second,Complex.real_smul]
  fun_prop

theorem line (f : F) (s t : ℝ) (x : v.E) :
    v.W ((s+t) • f) x = v.W (s • f) (v.W (t • f) x) := by
  have e : ((KillingReadings.covariance test) (s • f) (t • f)).im = 0 := by
    simp [rescale,second,Complex.real_smul,real_diagonal]
  rw [← mul_apply_eq_comp,v.law,e,add_smul]
  simp

def fieldFlow (f : F) : Stone.Flow v.E where
  U t := unitary test v (t • f)
  zero x := by
    change v.W ((0:ℝ) • f) x = x
    simp [v.unit]
  add := line test v f
  strong := strong test v f

end
end FromAxioms.PacketContinuity
