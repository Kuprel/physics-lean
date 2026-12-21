import math.JointShellSpace

/-!
# The spacetime Laplacian on a physical distribution

A single application inserts the Lorentz invariant E² − ‖p‖².
The time derivative has the opposite sign to the spatial terms.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

def laplacian (f : ℝ → Vec → ℝ) (t : ℝ) (x : Vec) :=
  deriv (deriv fun s : ℝ => f (t+s) x) 0 +
    ∑ i : Fin 3, deriv (deriv fun s : ℝ => f t (x+s • axis i)) 0

theorem congr {f g : ℝ → Vec → ℝ} (q : 0 < t)
    (e : ∀ u > 0, ∀ y, f u y = g u y) (x : Vec) :
    laplacian f t x = laplacian g t x := by
  have h : (fun s => f (t+s) x) =ᶠ[𝓝 (0:ℝ)] fun s => g (t+s) x := by
    filter_upwards [lt_mem_nhds (neg_lt_zero.mpr q)] with s a using e _ (by linarith) _
  rw [laplacian,laplacian,h.deriv.deriv_eq,show f t = g t from funext (e t q)]

theorem coord_sq (x : Vec) : ∑ i : Fin 3, (x i)^2 = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

theorem Power.squares (a : Power D k w) :
    Power D (k+2) (fun z => w z * D.E z ^ 2) := by
  simpa only [mul_neg,neg_mul,neg_neg,sq,mul_assoc] using a.time.time

theorem Power.coords (a : Power D k w) (i : Fin 3) :
    Power D (k+2) (fun z => w z * (D.P z i)^2) := by
  simpa only [sq,mul_assoc] using (a.space i).space i

theorem physical (a : Power D k w) (q : 0 < t) (x : Vec) :
    laplacian (response D w) t x = response D (fun z => w z * D.mass z ^ 2) t x := by
  have j (i : Fin 3) := ((a.coords i).phase x).finite q
  have u := (a.squares.phase x).finite q
  rw [laplacian,time_second a q]
  simp only [space_second a q,Finset.sum_neg_distrib,← sub_eq_add_neg]
  simp only [response,lap]
  rw [← integral_finsetSum _ (fun i _ => j i),← integral_sub u
    (integrable_finsetSum _ (fun i _ => j i))]
  apply integral_congr_ae
  filter_upwards [D.dispersion] with z e
  simp only [phase,← Finset.sum_mul,← Finset.mul_sum,coord_sq,e]
  ring

end
end Theory.JointShell
