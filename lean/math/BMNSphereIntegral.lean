import math.BMNSphereMeanDerivative

/-!
# The energy of the closed curve and its curvature derivative
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def curveEnergy (D : ℝ → Data) (g z : ℝ) := mean fun σ => energy (D σ) g z

theorem regular {D : ℝ → Data} (g σ : ℝ)
    (du : ContDiff ℝ 1 (fun s => (D s).u)) (dv : ContDiff ℝ 1 (fun s => (D s).v))
    (dw : ContDiff ℝ 1 (fun s => (D s).w)) (dc : ContDiff ℝ 1 (fun s => (D s).c)) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => energy (D p.2) g p.1) (0,σ) := by
  have u : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (D p.2).u) (0,σ) :=
    (du.comp contDiff_snd).contDiffAt
  have v : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (D p.2).v) (0,σ) :=
    (dv.comp contDiff_snd).contDiffAt
  have w : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (D p.2).w) (0,σ) :=
    (dw.comp contDiff_snd).contDiffAt
  have c : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (D p.2).c) (0,σ) :=
    (dc.comp contDiff_snd).contDiffAt
  have e : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => excess (D p.2) g p.1) (0,σ) := by
    unfold excess azimuth radius scale spatial
    unfold scale
    fun_prop (disch := norm_num)
  unfold energy
  fun_prop (disch := norm_num)

theorem curve_deriv {D : ℝ → Data} (g : ℝ)
    (du : ContDiff ℝ 1 (fun s => (D s).u)) (dv : ContDiff ℝ 1 (fun s => (D s).v))
    (dw : ContDiff ℝ 1 (fun s => (D s).w)) (dc : ContDiff ℝ 1 (fun s => (D s).c)) :
    HasDerivAt (curveEnergy D g) (mean fun σ => quartic (D σ) g) 0 :=
  mean_deriv (F := fun p => energy (D p.2) g p.1)
    (fun σ => regular g σ du dv dw dc) (fun σ => correction_deriv (D σ) g)

theorem pair_deriv {w : ℝ} (hw : 0 < w) (p : Pair) (g : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (curveEnergy (moving p w n t) g)
      (mean fun σ => quartic (moving p w n t σ) g) 0 := by
  apply curve_deriv
  all_goals
    simp only [waves hw,contractions,Pair.pattern]
    fun_prop (disch := positivity)

end
end Theory.PlaneWave.Sphere
