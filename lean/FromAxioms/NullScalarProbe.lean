import FromAxioms.LightFrontDisks
import FromAxioms.NullRapidity

/-!
# Local probes for the null scalar

Use an analytic rapidity cutoff and a transverse approximate
identity. With p = exp(2s) the shell measure is ds = dp/(2p).
The field couples through W(i r e), with its normalization fixed by
the null symplectic form. Only the vacuum-subtracted two-point
function will be taken to the sharp limit.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

def κ (ℏ : ℝ) := Real.sqrt (ℏ/(2*π))

def window (z : ℂ) (n : ℕ) := (Disk.region z (area n)).carrier

theorem window_meas (z : ℂ) (n : ℕ) : MeasurableSet (window z n) :=
  (Disk.region z (area n)).measurable

theorem window_volume (z : ℂ) (n : ℕ) :
    volume (window z n) = volume (Disk.disk z (area n)) :=
  Disk.point_preserves.measure_preimage measurableSet_closedBall.nullMeasurableSet

theorem window_finite (z : ℂ) (n : ℕ) : volume (window z n) < ⊤ := by
  rw [window_volume]
  exact measure_closedBall_lt_top

theorem window_area (z : ℂ) (n : ℕ) : volume.real (window z n) = area n := by
  rw [Measure.real,window_volume]
  exact Disk.area (area_pos n) z

theorem window_shrink (z : ℂ) {S : Set ℂ} (h : S ∈ 𝓝 z) :
    ∀ᶠ n in atTop, ∀ y ∈ window z n, Disk.point y ∈ S :=
  (area_limit.eventually ((Disk.patches z).shrink S h)).mono fun _ e _ k => e k

def transverse (z : ℂ) (n : ℕ) : K :=
  indicatorConstLp 2 (window_meas z n) (window_finite z n).ne ((area n : ℂ)⁻¹)

theorem transverse_ae (z : ℂ) (n : ℕ) :
    ⇑(transverse z n) =ᵐ[volume] (window z n).indicator (fun _ => ((area n : ℂ)⁻¹)) :=
  indicatorConstLp_coeFn

def probe (C : Cut) (ℏ : ℝ) (z : ℂ) (u a : ℝ) (n : ℕ) : One :=
  C.T (along u ((-I * κ ℏ) • tensor (ray a n) (transverse z n)))

open Classical in
theorem probe_ae (C : Cut) (ℏ : ℝ) (z : ℂ) (u a : ℝ) (n : ℕ) :
    ⇑(probe C ℏ z u a n) =ᵐ[volume] fun p =>
      if p.2 ∈ window z n then
        unit (momentum p.1 * (C.height p.2 + u)) *
          (-I * κ ℏ * (gaussian n ((p.1:ℂ)+a) * (area n : ℂ)⁻¹))
      else 0 := by
  let b := tensor (ray a n) (transverse z n)
  filter_upwards [C.T_ae (along u ((-I * κ ℏ) • b)),along_ae u ((-I * κ ℏ) • b),
    Lp.coeFn_smul (-I * κ ℏ) b,tensor_ae (ray a n) (transverse z n),
    first_ae (Y:=Plane) (ray_ae a n),second_ae (X:=ℝ) (transverse_ae z n)] with p f g i j k l
  change C.T (along u ((-I * κ ℏ) • b)) p = _
  rw [f,g,i,Pi.smul_apply,show b p = _ from j,k,l]
  by_cases d : p.2 ∈ window z n <;>
    simp [d,mul_add,unit_add,mul_assoc]

end
end FromAxioms.NullStress
