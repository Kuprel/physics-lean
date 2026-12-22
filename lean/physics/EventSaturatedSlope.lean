import physics.EventBoundaryCorrection
import physics.EventCubicEnergy

/-!
# Attaining the radial null bound while matching finite data

At the target radius the corrected slope is exactly −1/8020.
The halo then has D' = 0. Multiples between zero and one fill
the entire gap back to the unperturbed density.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (k : ι → Kernel) (s : κ → ℝ)

theorem reaches {δ : ℝ} (d : 0 < δ) :
    ∃ f : jets 20, Silent k s f ∧ f.val 20 = (0,-1/8020) ∧ Allowed f ∧
      ∀ r, |(f.val r).1| < δ := by
  obtain ⟨n,x,g,v,a,w⟩ := ((shrinks_uniformly (half_pos d)).and
    (correct k s (lt_min (half_pos d) (by norm_num : (0:ℝ) < 1/50000)))).exists
  refine ⟨_,a,w,stable n (v.le.trans (min_le_right _ _)),fun r => ?_⟩
  change |((profile n).val r).1 + ((cube g).val r).1| < δ
  have p := tiny (v.trans_le (min_le_left _ _)) r
  exact (abs_add_le _ _).trans_lt (by linarith only [p,x r])

theorem segment {δ z : ℝ} (d : 0 < δ) (m : z ∈ Icc (0:ℝ) 1) :
    ∃ f : jets 20, Silent k s f ∧ f.val 20 = (0,z*(-1/8020)) ∧ Allowed f ∧
      ∀ r, |(f.val r).1| < δ := by
  obtain ⟨g,u,y,h,b⟩ := reaches k s d
  refine ⟨z • g,u.smul z,?_,?_,fun r => ?_⟩
  · change z • g.val 20 = _
    simp [y]
  · intro r w
    change 0 ≤ 1+z*(g.val r).1+(r^3+r)*(z*(g.val r).2)
    have q := h r w
    rw [factorAt] at q
    linarith only [m.2,mul_nonneg m.1 q]
  change |z*(g.val r).1| < δ
  rw [abs_mul,abs_of_nonneg m.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) m.2).trans_lt (b r)

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
