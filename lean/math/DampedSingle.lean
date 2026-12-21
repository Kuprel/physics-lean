import math.DampedEdge
import math.RadialShellQuotient

/-!
# A single mass as an instance of the scalar inversion

Integration of each radial derivative identifies the two primitives
with the lower-dimensional kernels, all the way down to mass zero.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem sixth_particle (h : 0 ≤ m) : Sixth (particle m h) := by
  intro s t p q
  have w := quotient_anti le_rfl h p q
  have u := p.trans_le q
  rw [massless 2 u,massless 2 p] at w
  change kernel 2 t m ≤ (s/t)^6*kernel 2 s m
  norm_num [Nat.factorial] at w
  field_simp at w ⊢
  linarith only [w]

theorem primitive_kernel (n : ℕ) (h : 0 ≤ m) (p : 0 < t) :
    primitive (fun r => kernel (n+1) r m) t = (2*(n:ℝ)+3)*kernel n t m := by
  have e (r : ℝ) (v : r ∈ Ici t) :
      HasDerivAt (fun s => (2*(n:ℝ)+3)*kernel n s m) (-(r*kernel (n+1) r m)) r := by
    refine ((kernel_diff n (p.trans_le v) h).const_mul _).congr_deriv ?_
    field_simp
  have a := (kernel_limit n h).const_mul (2*(n:ℝ)+3)
  rw [mul_zero] at a
  have z := integral_Ioi_of_hasDerivAt_of_nonpos' e
    (fun _ j => neg_nonpos.mpr (mul_nonneg (p.trans j).le (kernel_nonneg _ _ _))) a
  rw [integral_neg,zero_sub,neg_inj] at z
  exact z

theorem scalar_particle (h : 0 ≤ m) (p : 0 < t) :
    scalar (particle m h) t = MassProfile.kernel t m := by
  have e (r : ℝ) (q : r ∈ Ioi t) :
      r*primitive (particle m h).Y r = 5*(r*kernel 1 r m) := by
    change r*primitive (fun u => kernel (1+1) u m) r = _
    rw [primitive_kernel 1 h (p.trans q)]
    norm_num
    ring
  rw [scalar,primitive,setIntegral_congr_fun measurableSet_Ioi e,integral_const_mul]
  have u := primitive_kernel 0 h p
  norm_num [primitive,zero_kernel] at u
  rw [u]
  ring

theorem particle_law (h : 0 ≤ m) : MassUV.Law (scalar (particle m h)) (Measure.dirac m) := by
  refine ⟨MassLaplace.supported.mpr ?_,fun _ _ => integrable_dirac (by finiteness),fun t p => ?_⟩
  · rw [ae_dirac_eq]; exact h
  rw [integral_dirac,scalar_particle h p]

end
end Theory.DampedRadial
