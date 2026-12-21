import math.JointShellMixture

/-!
# Recovering powers of invariant mass from the joint transform

The physical transform and the radial representation agree after every
number of applications of the spacetime Laplacian. In particular their
even mass moments agree after any further positive time displacement.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

open RadialShell

def Reads (D : Data X) (F : ℝ → ℝ) :=
  ∀ t > 0, ∀ x : Vec, (∫ z, exp (-t*D.E z) * cos ⟪D.P z,x⟫_ℝ ∂D.law) = F (distance t x)

theorem Reads.powers (e : Reads D F) (d : MassUV.Law F μ) (n : ℕ) :
    ∀ t > 0, ∀ x, response D (fun z => D.mass z ^ (2*n)) t x =
      mixture μ (2*n) t x := by
  induction n with
  | zero =>
    intro t q x
    simp only [Nat.mul_zero,mixture,moment_zero,total_zero d (distance_pos q x),
      response,lap,phase,pow_zero,one_mul]
    exact (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans (e _ q x)
  | succ n ih =>
    intro t q x
    have a := JointShell.congr q ih x
    rw [physical (power_mass D _) q,invariant d _ q] at a
    simpa only [Nat.mul_succ,pow_add] using a

theorem Reads.moments (e : Reads D F) (d : MassUV.Law F μ) (n : ℕ) (q : 0 < t) :
    (∫ z, D.mass z ^ (2*n) * exp (-t*D.E z) ∂D.law) =
    ∫ m, m^(2*n) * MassProfile.kernel (1+t) m ∂μ := by
  have a := e.powers d n _ q 0
  have b : distance t 0 = 1+t := by simp [distance,sqrt_sq (show 0 ≤ 1+t by positivity)]
  simpa only [response,lap,phase,inner_zero_right,cos_zero,mul_one,mixture,b,moment,zero_kernel]
    using a

end
end Theory.JointShell
