import math.PatchLimit
import physics.WickPatches

namespace Theory.PatchLimit
open Filter Topology Finset MeasureTheory ProbabilityTheory
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coeff size size_pos)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open GaussianVectors (Vec samples continuum)
open SmearedQuartic (values renorm diag counters)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {m : ℝ}

open WickTail (Local)
open NelsonStability (localGrid)
open WickPatches (action)
open UniformClustering (radius)
variable {t L : ℝ} {φ : Test}

theorem approximate (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : 2*t ≤ radius)
    (c : HasCompactSupport (fun x => φ x)) (b : ∀ x, 0 ≤ φ x) (a : ∀ x, φ x ≤ 1)
    (f : I → Test) (F : Vec I →ᵇ ℝ) (R S : Rotation) {ε : ℝ} (e : 0 < ε) :
    ∃ l : ℝ, (∀ᶠ n in atTop, dist (orient m t φ f F R n) l < ε) ∧
      (∀ᶠ n in atTop, dist (orient m t φ f F S n) l < ε) := by
  let L := max (16 * size (pull R φ)) (16 * size (pull S φ))
  have hl : 0 ≤ L := le_max_of_le_left (mul_nonneg (by norm_num) (size_pos _))
  let B := ‖F‖+1
  have hp : 0 < B := by unfold B; positivity
  obtain ⟨K,δ,k,r,z⟩ := CappedWeight.uniform ht hs hl (div_pos (half_pos e) hp)
  obtain ⟨J,inst,g,u,v,w⟩ := split φ c b R S r
  let l := ∫ y, bounded t k F (y,target g hm)
    ∂(continuum hm (Sum.elim f g) : Measure (Vec (I ⊕ J)))
  have near (T : Rotation) (d : 16 * size (pull T φ) ≤ L) (s : Narrow g T δ) :
      ∀ᶠ n in atTop, dist (orient m t φ f F T n) l < ε := by
    have y := rotated hm t k f g (fun j => (u.mass j).ne') T F
    filter_upwards [cover u T,Metric.tendsto_nhds.mp y _ (half_pos e)] with n hn h
    have hw := local_weight b a T n
    have hw' : Local (coeff (pull T φ) : Site n → ℝ) L :=
      ⟨hw.nonneg,hw.cell,hw.area.trans d⟩
    have q := z hm hw' hn (small s n)
    let X := values (fun i => pull T (f i)) n
    have A : Continuous (fun x => F (X x)) := F.continuous.comp X.continuous
    have D : ∀ x, |F (X x)| ≤ B := fun x => by
      rw [← Real.norm_eq_abs]
      exact (F.norm_coe_le_norm _).trans (lt_add_one _).le
    have C := (localGrid m _ hw.nonneg).stable
    have P := WickPatches.observable (law n m) (fun j => mass (pull T (g j)) n)
      (WickPatches.average (fun j => prob (pull T (g j)) n) (grid n m).field)
    refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ h).trans_eq (add_halves ε))
    rw [Real.dist_eq]
    exact (CappedWeight.test A D C P ht k).trans
      ((mul_le_mul_of_nonneg_left q hp.le).trans_eq (mul_div_cancel₀ _ hp.ne'))
  exact ⟨l,near R (le_max_left _ _) v,near S (le_max_right _ _) w⟩

end
end Theory.PatchLimit

namespace Theory.PatchLimit
open Filter Topology Finset MeasureTheory ProbabilityTheory
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coeff size size_pos)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open GaussianVectors (Vec samples continuum)
open SmearedQuartic (values renorm diag counters)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {m : ℝ}

open WickTail (Local)
open NelsonStability (localGrid)
open WickPatches (action)
open UniformClustering (radius)
variable {t L : ℝ} {φ : Test}

theorem raw_limit (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : 2*t ≤ radius)
    (c : HasCompactSupport (fun x => φ x)) (b : ∀ x, 0 ≤ φ x) (a : ∀ x, φ x ≤ 1)
    (f : I → Test) (F : Vec I →ᵇ ℝ) :
    ∃ l : ℝ, ∀ R, Tendsto (orient m t φ f F R) atTop (𝓝 l) :=
  shared identity _ (fun R S _ => approximate hm ht hs c b a f F R S)

open QuarticPressure (price Z)
omit [Fintype I] in
theorem partition (hm : 1 ≤ m) (ht : 0 ≤ t) (b : ∀ x, 0 ≤ φ x) (a : ∀ x, φ x ≤ 1)
    (f : I → Test) (n : ℕ) :
    1 ≤ Real.exp (price * (t * (16 * size (pull identity φ)))) *
      orient m t φ f 1 identity n := by
  have hw := local_weight b a identity n
  have h := QuarticPressure.ratio hm (le_refl (0:ℝ)) UniformClustering.radius_pos.le ht
    hw.nonneg hw.cell hw.nonneg
  simp only [TiltedProjection.zero,zero_mul,sub_zero] at h
  simp_rw [abs_of_nonneg (mul_nonneg ht (hw.nonneg _)),← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.area ht) QuarticPressure.price_pos.le))
    ((localGrid m _ hw.nonneg).stable.partition ht).le)

/-- The normalized interacting laws converge in bounded continuous tests
along the whole sequence at fixed smooth interaction profile. Rotate the
profile and all observations together to get exactly the same limit. -/
theorem local_limit (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : 2*t ≤ radius)
    (c : HasCompactSupport (fun x => φ x)) (b : ∀ x, 0 ≤ φ x) (a : ∀ x, φ x ≤ 1)
    (f : I → Test) (F : Vec I →ᵇ ℝ) :
    ∃ l : ℝ, ∀ R, Tendsto (mean m t (pull R φ) (fun i => pull R (f i)) F)
      atTop (𝓝 l) := by
  obtain ⟨v,x⟩ := raw_limit hm ht hs c b a f F
  obtain ⟨z,y⟩ := raw_limit hm ht hs c b a f 1
  have p : z ≠ 0 := by
    have u := ge_of_tendsto ((y identity).const_mul
      (Real.exp (price * (t * (16 * size (pull identity φ))))))
      (Eventually.of_forall (partition hm ht b a f))
    intro e
    rw [e,mul_zero] at u
    exact zero_lt_one.not_ge u
  exact ⟨v/z,fun R => (x R).div (y R) p⟩

end
end Theory.PatchLimit
