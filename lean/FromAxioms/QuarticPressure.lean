import FromAxioms.UniformClustering

/-!
# Pressure under a change of the quartic interaction region

The diagonal variance is not bounded independently of the mesh.
In the expectation of a Wick vertex it occurs only through the
difference from the free variance. The other term is a connected
fourth moment at coinciding sites, controlled by the tree bound.

The ratio of partition functions then costs only the total change in
the interaction weights, even when their common support is extensive.
-/
namespace FromAxioms.QuarticPressure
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

theorem insertion (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) (i : Site n) :
    let G := localGrid m w hw
    mean (law n m) G.action (G.vertex i) t =
      3 * (two m t w hw i i - green m i i)^2 - deficit m t w hw i i i i := by
  let G := localGrid m w hw
  let c := green m i i
  let y := SecondGriffiths.pair i i
  have h := SecondGriffiths.obs m i i
  have hv : Var[G.field i; law n m] = c :=
    variance_eval_multivariateGaussian (μ := 0)
      (QuarticLattice.positive n (zero_lt_one.trans_le hm)).inv.posSemidef i
  have e : G.vertex i = fun x => y x * y x - 6*c*y x + 3*c^2 := by
    ext x
    rw [Grid.vertex,hv]
    change GaussianVertex.wick c (x i) = _
    unfold GaussianVertex.wick y SecondGriffiths.pair
    ring
  change mean (law n m) G.action (G.vertex i) t = _
  rw [e,HermiteResponse.add G.stable ht
    ((h.mul h).sub ((Observable.const _ _).mul h)) (Observable.const _ _),
    HermiteResponse.sub G.stable ht (h.mul h) ((Observable.const _ _).mul h),
    HermiteResponse.scale,HermiteResponse.const G.stable ht]
  change four m t w hw i i i i - 6*c*two m t w hw i i + 3*c^2 =
    3 * (two m t w hw i i - c)^2 - _
  simp only [deficit]
  ring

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

section
variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {F G : E → ℝ}

def partition (μ : Measure E) (F : E → ℝ) (t : ℝ) := raw μ F (fun _ => 1) t

theorem compare (h : Stable μ F) (g : Stable μ G) (ht : 0 ≤ t) (hs : 0 ≤ s)
    {a : ℝ} (p : mean μ F (fun x => s * G x - t * F x) t ≤ a) :
    partition μ F t ≤ exp a * partition μ G s := by
  let K := fun x => s * G x - t * F x
  have k : Observable μ K := ((Observable.const _ _).mul g.toObservable).sub
    ((Observable.const _ _).mul h.toObservable)
  have u := h.weighted (Observable.const _ 1) ht
  have b : raw μ F K t ≤ a * partition μ F t := (div_le_iff₀ (h.partition ht)).mp p
  have j : (a+1)*partition μ F t - raw μ F K t ≤ exp a * partition μ G s := by
    unfold partition raw
    rw [← integral_const_mul,← integral_sub (u.const_mul _) (h.weighted k ht),
      ← integral_const_mul]
    apply integral_mono ((u.const_mul _).sub (h.weighted k ht))
      ((g.weighted (Observable.const _ 1) hs).const_mul _)
    intro x
    simp only [Pi.sub_apply,one_mul,← sub_mul]
    rw [← exp_add,show a + -s*G x = (a-K x) + -t*F x by unfold K; ring,exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [add_one_le_exp (a-K x)]
  linarith only [b,j]

end

def Z (m t : ℝ) (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) :=
  partition (law n m) (localGrid m w hw).action t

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
end FromAxioms.QuarticPressure
