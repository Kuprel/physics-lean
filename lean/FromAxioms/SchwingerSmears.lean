import FromAxioms.SchwingerPatch
import FromAxioms.SchwartzMoves

/-!
# Compact tests along the common complex time direction

An integral against a compactly supported test is holomorphic on the
lower half-plane. Its real translation can equivalently be applied to
the test. This keeps its support inside a prescribed larger ball.
-/
namespace FromAxioms.SchwingerSmears
open Filter Topology Metric Set MeasureTheory Complex
open HeatWords (domain)
open FiniteEdge (point embed Test slice)
open SchwartzEdge (pairing testDerivative)
open scoped SchwartzMap ContDiff
noncomputable section
variable {ι : Type} [Fintype ι]

theorem open_half : IsOpen HeatBoundary.lower := isOpen_lt continuous_im continuous_const

theorem integrated {f : ℂ → (ι → ℝ) → ℂ}
    (c : ContinuousOn (Function.uncurry f) (HeatBoundary.lower ×ˢ Set.univ))
    (j : ∀ x, DifferentiableOn ℂ (fun w => f w x) HeatBoundary.lower)
    (p : Test ι) (k : HasCompactSupport ⇑p) :
    DifferentiableOn ℂ (fun z => ∫ x, p x * f z x) HeatBoundary.lower := by
  intro z hz
  obtain ⟨r,a,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (open_half.mem_nhds hz)
  have u : closedBall z (r/2) ∈ 𝓝 z := closedBall_mem_nhds z (half_pos a)
  have cf (w) (hw : w ∈ HeatBoundary.lower) : Continuous (f w) :=
    c.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hw,trivial⟩)
  let g (w : ℂ) (x : ι → ℝ) := deriv (fun v => f v x) w
  have slope (x : ι → ℝ) (w : ℂ) (hw : w ∈ HeatBoundary.lower) :
      HasDerivAt (fun v => f v x) (g w x) w :=
    ((j x).differentiableAt (open_half.mem_nhds hw)).hasDerivAt
  have cg : AEStronglyMeasurable (g z) volume := by
    let q (t : ℝ) (x : ι → ℝ) := (t:ℂ)⁻¹ • (f (z+t) x - f z x)
    have e : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (continuous_ofReal.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ofReal_ne_zero.mpr (show 0 < t from ht).ne'
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (f := q) (fun t => ?_)
      (Eventually.of_forall fun x => (slope x z hz).tendsto_slope_zero.comp e)
    have m : z+t ∈ HeatBoundary.lower := by simpa [HeatBoundary.lower] using hz
    exact (((cf (z+t) m).sub (cf z hz)).const_smul (t:ℂ)⁻¹).aestronglyMeasurable
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z r).prod k.isCompact).exists_bound_of_continuousOn
    (c.mono (fun _ h => ⟨b h.1,trivial⟩))
  have lo : closedBall z (r/2) ⊆ HeatBoundary.lower :=
    (closedBall_subset_closedBall (half_le_self a.le)).trans b
  have bound (w : ℂ) (hw : w ∈ closedBall z (r/2)) (x : ι → ℝ) (hx : p x ≠ 0) :
      ‖g w x‖ ≤ C / (r/2) := by
    have u' : closedBall w (r/2) ⊆ closedBall z r := by
      intro v hv
      exact mem_closedBall.mpr ((dist_triangle v w z).trans
        ((add_le_add (mem_closedBall.mp hv) (mem_closedBall.mp hw)).trans_eq (add_halves r)))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos a)
      ((j x).diffContOnCl_ball (u'.trans b))
      (fun v hv => hC (v,x) ⟨u' (sphere_subset_closedBall hv),subset_tsupport _ hx⟩)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun w x => p x * f w x) (F' := fun w x => p x * g w x) u
    (by filter_upwards [u] with w hw using
      (p.continuous.mul (cf w (lo hw))).aestronglyMeasurable)
    ((p.continuous.mul (cf z hz)).integrable_of_hasCompactSupport k.mul_right)
    (p.continuous.aestronglyMeasurable.mul cg)
    (Eventually.of_forall fun x w hw => by
      by_cases e : p x = 0
      · simp [e]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound w hw x e) (norm_nonneg _))
    (p.integrable.norm.mul_const (C / (r/2)))
    (Eventually.of_forall fun x w hw => (slope x w (lo hw)).const_mul _)
  exact h.2.differentiableAt.differentiableWithinAt

def diag (ι : Type) [Fintype ι] : ℂ →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)

def line (z : ℂ) (x : ι → ℝ) := embed x + diag ι z

theorem line_mem {z : ℂ} (h : z ∈ HeatBoundary.lower) (x : ι → ℝ) :
    line z x ∈ domain ι := by
  intro i
  change ((x i:ℂ) + z).im < 0
  rwa [add_im,ofReal_im,zero_add]

def average (W : (ι → ℂ) → ℂ) (p : Test ι) (z : ℂ) := ∫ x, p x * W (line z x)

theorem analytic {W : (ι → ℂ) → ℂ} (a : DifferentiableOn ℂ W (domain ι))
    (p : Test ι) (k : HasCompactSupport ⇑p) : DifferentiableOn ℂ (average W p) HeatBoundary.lower := by
  have c : Continuous (fun q : ℂ × (ι → ℝ) => line q.1 q.2) := by unfold line; fun_prop
  have m : MapsTo (fun q : ℂ × (ι → ℝ) => line q.1 q.2)
      (HeatBoundary.lower ×ˢ Set.univ) (domain ι) := fun _ h => line_mem h.1 _
  refine integrated (f := fun z x => W (line z x))
    (a.continuousOn.comp c.continuousOn m) ?_ p k
  intro x
  exact a.comp (f := fun z => line z x) (by unfold line; fun_prop)
    (fun _ h => line_mem h x)

def move (t : ℝ) (p : Test ι) := SchwartzMoves.move (fun _ => t) p

theorem move_cont (p : Test ι) : Continuous (fun t => move t p) :=
  (SchwartzMoves.orbit p).comp (continuous_pi fun _ => continuous_id)

theorem translate (W : (ι → ℂ) → ℂ) (p : Test ι) (z : ℂ) :
    average W p z = pairing (slice W) (move z.re p) (-z.im) := by
  let u : ι → ℝ := fun _ => z.re
  have e (x : ι → ℝ) : point (-z.im) (x+u) = line z x := by
    funext i
    rw [FiniteEdge.coords]
    change ((x i + z.re : ℝ) : ℂ) - ((-z.im : ℝ) : ℂ)*I = (x i:ℂ)+z
    rw [ofReal_add,ofReal_neg,neg_mul,sub_neg_eq_add,add_assoc,re_add_im]
  unfold average pairing slice
  conv_rhs => rw [← integral_add_right_eq_self _ u]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change p x * W (line z x) = p (x+u-u) * W (point (-z.im) (x+u))
  rw [e,add_sub_cancel_right]

theorem support {p : Test ι} {x : ι → ℝ} {r t : ℝ} (h : tsupport ⇑p ⊆ ball x r)
    (u : |t| < r) : tsupport ⇑(move t p) ⊆ ball x (r+r) := by
  let v : ι → ℝ := fun _ => t
  have a : tsupport ⇑(move t p) ⊆ (fun y => y-v) ⁻¹' tsupport ⇑p := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
    intro y hy
    exact subset_tsupport ⇑p (show p (y-v) ≠ 0 from hy)
  intro y hy
  have e : ‖v‖ ≤ |t| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).mpr fun i => ?_
    exact (Real.norm_eq_abs t).le
  have g : dist y (y-v) < r := by rw [dist_eq_norm,sub_sub_cancel]; exact e.trans_lt u
  exact mem_ball.mpr ((dist_triangle y (y-v) x).trans_lt
    (add_lt_add g (mem_ball.mp (h (a hy)))))

theorem compact_ball {p : Test ι} {x : ι → ℝ} {r : ℝ} (h : tsupport ⇑p ⊆ ball x r) :
    HasCompactSupport ⇑p :=
  (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _)
    (h.trans ball_subset_closedBall)

end
end FromAxioms.SchwingerSmears
