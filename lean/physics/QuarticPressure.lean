import math.QuarticPressure
import physics.UniformClustering

/-!
# Pressure under a change of the quartic interaction region

The diagonal variance is not bounded independently of the mesh.
In the expectation of a Wick vertex it occurs only through the
difference from the free variance. The other term is a connected
fourth moment at coinciding sites, controlled by the tree bound.

The ratio of partition functions then costs only the total change in
the interaction weights, even when their common support is extensive.
-/
namespace Theory.QuarticPressure
open Real MeasureTheory ProbabilityTheory Finset
open QuarticLattice MassiveGreen StableTilt QuarticGibbs NelsonStability
open LatticeGriffiths (two)
open LatticeSkeleton (deficit four)
open TorusDecay (B bpos)
open UniformClustering (radius trial)
noncomputable section

variable {n : ℕ} {m t s : ℝ} {w v : Site n → ℝ}

def price := 3 + 24 * (73*B)

theorem price_pos : 0 < price := by have := bpos; unfold price; positivity

theorem bound (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ spacing n ^ 2) (i : Site n) :
    let G := localGrid m w hw
    |mean (law n m) G.action (G.vertex i) t| ≤ price := by
  have h := trial hm ht hs hw hu
  have u := TreeConvolution.tree hm ht hw hu h i i
  rw [TorusDecay.W,TorusDecay.self,zero_div,exp_zero,one_mul] at u
  dsimp only
  rw [insertion hm ht hw]
  unfold price
  refine (abs_sub _ _).trans (add_le_add ?_ (u.trans ?_))
  · rw [abs_of_nonneg (by positivity)]
    have e : (two m t w hw i i - green m i i)^2 ≤ (1:ℝ)^2 :=
      sq_le_sq.mpr (by rw [abs_one]; exact UniformClustering.diag h i)
    linarith only [e]
  · have := bpos
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (UniformClustering.small ht hs).1) (by positivity)

theorem ratio (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius) (hp : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ spacing n ^ 2) (hv : ∀ i, 0 ≤ v i) :
    Z m t w hw ≤ exp (price * ∑ i, |s*v i - t*w i|) * Z m s v hv := by
  let G := localGrid m w hw
  let H := localGrid m v hv
  refine compare G.stable H.stable ht hp ?_
  have e : (fun x => s * H.action x - t * G.action x) =
      fun x => ∑ i, (s*v i - t*w i) * G.vertex i x := by
    ext x
    change s * (∑ i, v i * G.vertex i x) - t * (∑ i, w i * G.vertex i x) = _
    simp only [sub_mul,mul_assoc,mul_sum,sum_sub_distrib]
  rw [e,StableTilt.linear G.stable ht _ G.vertex_obs,mul_sum]
  apply sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (bound hm ht hs hw hu i) (abs_nonneg _)

end
end Theory.QuarticPressure
