import math.FluxMoments
import math.LLMEquations

/-!
# A centered black droplet with a circular hole

The removed area is πs. Enlarge and translate the outer disk so
the total area and dipole stay fixed. Measure the angular momentum
by the excess second moment over the unit disk.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Topology
open Real (pi)

def outer (s : ℝ) := Real.sqrt (1+s)
def shift (s : ℝ) (p : ℂ) := (s / outer s) • p
def spot (s : ℝ) (p : ℂ) := outer s • p
def hole (s : ℝ) (p : ℂ) : ℂ → ℝ :=
  disk (shift s p) (outer s) - disk (spot s p) (Real.sqrt s)

def charge (s : ℝ) (f : ℂ → ℝ) := (inertia f - inertia black) / (pi*s)

variable {s : ℝ} {p : ℂ}

theorem outer_pos (hs : 0 ≤ s) : 0 < outer s := by unfold outer; positivity

theorem outer_sq (hs : 0 ≤ s) : outer s ^ 2 = 1+s := Real.sq_sqrt (by positivity)

theorem hole_integrable (s : ℝ) (p : ℂ) : Integrable (hole s p) :=
  (disk_integrable _ _).sub (disk_integrable _ _)

theorem field (s : ℝ) (p : ℂ) :
    Equations (signed (surface (hole s p))) (first (hole s p)) (second (hole s p)) :=
  equations (hole_integrable s p)

theorem hole_area (hs : 0 ≤ s) (p : ℂ) : (∫ z, hole s p z) = pi := by
  rw [hole,integral_sub' (disk_integrable _ _) (disk_integrable _ _),
    area _ (outer_pos hs).le,area _ (Real.sqrt_nonneg _),Real.sq_sqrt hs,outer_sq hs]
  ring

theorem centered (hs : 0 < s) (p : ℂ) : dipole (hole s p) = 0 := by
  have h := outer_pos hs.le
  rw [hole,dipole_sub,disk_dipole _ h,disk_dipole _ (Real.sqrt_pos.mpr hs),
    shift,spot,smul_smul,smul_smul,Real.sq_sqrt hs.le,sub_eq_zero]
  congr 1
  field_simp

theorem vacuum_inertia : inertia black = pi / 2 := by
  change inertia (disk 0 1) = _
  rw [disk_inertia 0 one_pos,norm_zero]
  ring

theorem hole_charge (hs : 0 < s) (p : ℂ) : charge s (hole s p) = 1 - ‖p‖^2 := by
  have h := outer_pos hs.le
  rw [charge,hole,inertia_sub,disk_inertia _ h,disk_inertia _ (Real.sqrt_pos.mpr hs),
    Real.sq_sqrt hs.le,shift,spot,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,div_pow,outer_sq hs.le,vacuum_inertia]
  have t := Real.pi_pos
  field_simp
  ring

theorem enclosed (hp : ‖p‖ < 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), dist (spot s p) (shift s p) + Real.sqrt s < outer s := by
  have a : Continuous outer := by unfold outer; fun_prop
  have b : ContinuousAt (fun s => dist (spot s p) (shift s p) + Real.sqrt s) 0 := by
    unfold spot shift
    fun_prop (disch := exact (outer_pos le_rfl).ne')
  exact (b.eventually_lt a.continuousAt (by simp [spot,shift,outer,hp])).filter_mono
    nhdsWithin_le_nhds

theorem binary (h : dist (spot s p) (shift s p) + Real.sqrt s < outer s) (z : ℂ) :
    hole s p z = 0 ∨ hole s p z = 1 := by
  by_cases t : z ∈ ball (spot s p) (Real.sqrt s)
  · have v : z ∈ ball (shift s p) (outer s) := by
      rw [mem_ball] at t ⊢
      linarith [dist_triangle z (spot s p) (shift s p)]
    simp only [hole,Pi.sub_apply,disk,Set.indicator_of_mem t,Set.indicator_of_mem v,
      sub_self,true_or]
  by_cases v : z ∈ ball (shift s p) (outer s) <;> simp [hole,disk,t,v]

end
end Theory.Droplet.Flux
