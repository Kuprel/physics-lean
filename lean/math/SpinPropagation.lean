import Mathlib
import math.Irreducible

/-!
# Weighted propagation bounds for spin interactions

Work in the ambient quasi-local C*-algebra. Index the interaction terms,
including the factor i in each skew-adjoint generator. Two terms outside
one another's neighborhoods commute. A weighted sum of commutator norms
satisfies a volume-independent Grönwall estimate.
-/
namespace Theory.SpinPropagation
open NormedSpace Filter Topology
noncomputable section
variable {E ι : Type*} [CStarAlgebra E]

def bracket (x y : E) := x*y-y*x

def flow (g : E) (t : ℝ) (x : E) := exp (t • g) * x * exp (t • (-g))

theorem flow_zero (g x : E) : flow g 0 x = x := by simp [flow]

theorem flow_add (g x : E) (s t : ℝ) :
    flow g (s+t) x = flow g s (flow g t x) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℂ E
  have e (a : E) (u v : ℝ) : exp ((u+v) • a) = exp (u • a) * exp (v • a) := by
    rw [add_smul,exp_add_of_commute (((Commute.refl a).smul_left u).smul_right v)]
  unfold flow
  rw [e g,add_comm s t,e (-g)]
  simp only [mul_assoc]

theorem inverse (g x : E) (t : ℝ) : flow (-g) t (flow g t x) = x := by
  rw [show flow (-g) t = flow g (-t) by funext y; simp [flow], ← flow_add]
  simp [flow_zero]

theorem flow_norm {g : E} (h : star g = -g) (t : ℝ) (x : E) : ‖flow g t x‖ = ‖x‖ := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℂ E
  have hl : exp (t • g) ∈ unitary E :=
    exp_mem_unitary_of_mem_skewAdjoint (by rw [skewAdjoint.mem_iff]; simp [h])
  have hr : exp (t • (-g)) ∈ unitary E :=
    exp_mem_unitary_of_mem_skewAdjoint (by rw [skewAdjoint.mem_iff]; simp [h])
  exact (CStarRing.norm_mul_coe_unitary _ ⟨_,hr⟩).trans
    (CStarRing.norm_coe_unitary_mul ⟨_,hl⟩ x)

theorem flow_dist {g : E} (h : star g = -g) (t : ℝ) (x y : E) :
    dist (flow g t x) (flow g t y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← flow_norm h t (x-y)]
  simp only [flow,mul_sub,sub_mul]

theorem deriv_flow (g x : E) (t : ℝ) :
    HasDerivAt (fun u => flow g u x) (bracket g (flow g t x)) t := by
  refine (((hasDerivAt_exp_smul_const' g t).mul_const x).mul
    (hasDerivAt_exp_smul_const (-g) t)).congr_deriv ?_
  simp only [bracket,flow,mul_assoc,mul_neg,sub_eq_add_neg]

theorem moving {f : ℝ → E} {y : E} {t : ℝ} (d : HasDerivAt f y t) (g : E) :
    HasDerivAt (fun u => flow (-g) u (f u)) (flow (-g) t (y - bracket g (f t))) t := by
  refine (((hasDerivAt_exp_smul_const (-g) t).mul d).mul
    (hasDerivAt_exp_smul_const' (- -g) t)).congr_deriv ?_
  simp only [bracket,flow,neg_neg, Pi.mul_apply]
  noncomm_ring

def volume (H : ι → E) (S : Finset ι) := ∑ i ∈ S, H i

theorem skew {H : ι → E} (h : ∀ i, star (H i) = -H i) (S : Finset ι) :
    star (volume H S) = -volume H S := by simp [volume,star_sum,h]

theorem bound (x y : E) : ‖bracket x y‖ ≤ 2*‖x‖*‖y‖ := by
  have e := (norm_sub_le (x*y) (y*x)).trans (add_le_add (norm_mul_le x y) (norm_mul_le y x))
  unfold bracket
  linarith

theorem volume_bracket (H : ι → E) (S : Finset ι) (x : E) :
    bracket (volume H S) x = ∑ i ∈ S, bracket (H i) x := by
  simp only [volume,bracket,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]

variable [DecidableEq ι]

def near (N : ι → Finset ι) (S : Finset ι) (i : ι) := S.filter (· ∈ N i)
def far (N : ι → Finset ι) (S : Finset ι) (i : ι) := S.filter (· ∉ N i)

theorem interaction {H : ι → E} {N : ι → Finset ι}
    (sep : ∀ i j, j ∉ N i → Commute (H i) (H j)) (S : Finset ι) (i : ι) (x : E) :
    bracket (H i) (bracket (volume H S) x) -
      bracket (volume H (far N S i)) (bracket (H i) x) =
    bracket (H i) (bracket (volume H (near N S i)) x) := by
  have e : volume H S = volume H (near N S i) + volume H (far N S i) :=
    (Finset.sum_filter_add_sum_filter_not S (· ∈ N i) H).symm
  have c := Commute.sum_right (far N S i) H (H i)
    (fun j hj => sep i j (Finset.mem_filter.mp hj).2)
  have a := congrArg (fun z => z*x) c.eq
  rw [mul_assoc,mul_assoc] at a
  have b := congrArg (fun z => x*z) c.eq
  rw [e]
  unfold bracket volume
  noncomm_ring [a,b]

omit [DecidableEq ι] in
theorem comparison (f f' : ℝ → ι → E) (T : Finset ι) (v t : ℝ)
    (d : ∀ s i, HasDerivAt (fun u => f u i) (f' s i) s)
    (b : ∀ s, ∑ i ∈ T, ‖f' s i‖ ≤ v * ∑ i ∈ T, ‖f s i‖) :
    ∑ i ∈ T, ‖f t i‖ ≤ (∑ i ∈ T, ‖f 0 i‖) * Real.exp (v * |t|) := by
  let L := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : ↥T => E)).symm.toContinuousLinearMap
  let z := fun s => L (fun i => f s i)
  let y := fun s => L (fun i => f' s i)
  have dz (s : ℝ) : HasDerivAt z (y s) s :=
    L.hasFDerivAt.comp_hasDerivAt s (f := fun a (i : ↥T) => f a i)
      (hasDerivAt_pi.mpr fun i => d s i)
  have ln (g : ι → E) : ‖L (fun i => g i)‖ = ∑ i ∈ T, ‖g i‖ := by
    rw [PiLp.norm_eq_of_L1,Finset.sum_subtype T (fun _ => Iff.rfl)]
    rfl
  have e (s : ℝ) : HasDerivAt (fun a => z (a*t)) (t • y (s*t)) s := by
    simpa only [one_mul,Function.comp_def] using (dz (s*t)).scomp s ((hasDerivAt_id' s).mul_const t)
  have est (s : ℝ) : ‖t • y (s*t)‖ ≤ v * |t| * ‖z (s*t)‖ + 0 := by
    unfold y z
    rw [norm_smul,Real.norm_eq_abs,ln,ln,add_zero,mul_comm v, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _) (abs_nonneg _)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun a => z (a*t)) (f' := fun s => t • y (s*t)) (a := 0) (b := 1)
    (fun s _ => (e s).continuousAt.continuousWithinAt)
    (fun s _ => (e s).hasDerivWithinAt) le_rfl (fun s _ => est s) 1 ⟨zero_le_one,le_rfl⟩
  simpa only [gronwallBound_ε0,one_mul,zero_mul,sub_zero,mul_one,z,ln] using hg

def weight (H : ι → E) (w : ι → ℝ) (T : Finset ι) (x : E) :=
  ∑ i ∈ T, w i * ‖bracket (H i) x‖

/-- Each column is the weighted cost of all terms meeting one interaction. -/
def Rate (H : ι → E) (N : ι → Finset ι) (w : ι → ℝ) (v : ℝ) : Prop :=
  ∀ (T : Finset ι) (j : ι), ∑ i ∈ T with j ∈ N i, w i * (2*‖H i‖) ≤ v*w j

variable {H : ι → E} {N : ι → Finset ι} {w : ι → ℝ} {v : ℝ}

theorem charge (hw : ∀ i, 0 ≤ w i) (hv : 0 ≤ v) (rate : Rate H N w v)
    (S T : Finset ι) (sub : S ⊆ T) (x : E) :
    ∑ i ∈ T, w i * ‖bracket (H i) (bracket (volume H (near N S i)) x)‖ ≤
      v * weight H w T x := by
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ S, if j ∈ N i then w i * (2*‖H i‖) * ‖bracket (H j) x‖ else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter,← Finset.mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      refine (bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [volume_bracket]
      exact norm_sum_le _ _
    _ ≤ ∑ j ∈ S, v * w j * ‖bracket (H j) x‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (rate T j) (norm_nonneg _)
    _ ≤ _ := by
      unfold weight
      rw [Finset.mul_sum]
      simp only [mul_assoc]
      exact Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ =>
        mul_nonneg hv (mul_nonneg (hw i) (norm_nonneg _))

variable (sk : ∀ i, star (H i) = -H i)
  (sep : ∀ i j, j ∉ N i → Commute (H i) (H j))
  (hw : ∀ i, 0 ≤ w i) (hv : 0 ≤ v) (rate : Rate H N w v)
include sk sep hw hv rate

theorem propagate (S T : Finset ι) (sub : S ⊆ T) (x : E) (t : ℝ) :
    weight H w T (flow (volume H S) t x) ≤ weight H w T x * Real.exp (v * |t|) := by
  let z := fun s => flow (volume H S) s x
  let U := fun i => -volume H (far N S i)
  let f := fun s i => w i • flow (U i) s (bracket (H i) (z s))
  let y := fun s i => w i • flow (U i) s
    (bracket (H i) (bracket (volume H (near N S i)) (z s)))
  have d (s : ℝ) (i : ι) : HasDerivAt (fun u => f u i) (y s i) s := by
    have dz := deriv_flow (volume H S) x s
    have dc : HasDerivAt (fun t => bracket (H i) (z t))
        (bracket (H i) (bracket (volume H S) (z s))) s :=
      (dz.const_mul (H i)).sub (dz.mul_const (H i))
    have dg := moving dc (volume H (far N S i))
    rw [interaction sep S i] at dg
    exact dg.const_smul (w i)
  have rot (s : ℝ) (i : ι) (a : E) : ‖w i • flow (U i) s a‖ = w i * ‖a‖ := by
    have hu : star (U i) = -U i := by rw [show U i = _ from rfl,star_neg,skew sk]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i),flow_norm hu]
  have b (s : ℝ) : ∑ i ∈ T, ‖y s i‖ ≤ v * ∑ i ∈ T, ‖f s i‖ := by
    simp only [f,y,rot]
    exact charge hw hv rate S T sub (z s)
  have he := comparison f y T v t d b
  simp only [f,rot] at he
  simpa only [z,flow_zero,weight] using he

theorem compare_volumes (S T : Finset ι) (sub : S ⊆ T) (x : E) (t : ℝ)
    {k : ℝ} (hk : 0 < k) (tail : ∀ i ∈ T \ S, k ≤ w i) :
    dist (flow (volume H T) t x) (flow (volume H S) t x) ≤
      weight H w T x * Real.exp (v*|t|) * |t| / k := by
  let z := fun s => flow (volume H T) s x
  let g := fun s => flow (-volume H S) s (z s)
  let y := fun s => flow (-volume H S) s (bracket (volume H (T \ S)) (z s))
  have dg (s : ℝ) : HasDerivAt g (y s) s := by
    have d := moving (deriv_flow (volume H T) x s) (volume H S)
    have diff : volume H T - volume H S = volume H (T \ S) :=
      (Finset.sum_sdiff_eq_sub sub).symm
    have e (a : E) : bracket (volume H T) a - bracket (volume H S) a =
        bracket (volume H (T \ S)) a := by
      rw [← diff]
      unfold bracket
      noncomm_ring
    rw [e] at d
    exact d
  have b (s : ℝ) (hs : |s| ≤ |t|) :
      ‖y s‖ ≤ weight H w T x * Real.exp (v * |t|) / k := by
    have rev : star (-volume H S) = - -volume H S := by rw [star_neg,skew sk]
    unfold y
    rw [flow_norm rev,le_div_iff₀ hk,mul_comm,volume_bracket]
    calc
      _ ≤ k * ∑ i ∈ T \ S, ‖bracket (H i) (z s)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hk.le
      _ ≤ weight H w (T \ S) (z s) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (tail i hi) (norm_nonneg _)
      _ ≤ weight H w T (z s) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ =>
          mul_nonneg (hw i) (norm_nonneg _)
      _ ≤ _ := (propagate sk sep hw hv rate T T (Finset.Subset.refl _) x s).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hv))
          (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (norm_nonneg _)))
  have d (s : ℝ) : HasDerivAt (fun a => g (a*t)) (t • y (s*t)) s := by
    simpa only [one_mul,Function.comp_def] using (dg (s*t)).scomp s ((hasDerivAt_id' s).mul_const t)
  have be (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) 1) :
      ‖t • y (s*t)‖ ≤ |t| * (weight H w T x * Real.exp (v * |t|) / k) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (b _ (by rw [abs_mul,abs_of_nonneg hs.1]
                                             exact mul_le_of_le_one_left (abs_nonneg _) hs.2.le))
      (abs_nonneg _)
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (d s).hasDerivWithinAt) be 1 ⟨zero_le_one,le_rfl⟩
  rw [one_mul,zero_mul,sub_zero,mul_one,← dist_eq_norm] at e
  have rev : star (-volume H S) = - -volume H S := by rw [star_neg,skew sk]
  rw [← flow_dist rev t,inverse]
  simpa only [g,z,flow_zero,mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using e

/-- A local observable commutes with all but finitely many interaction terms. -/
def Local (H : ι → E) (x : E) := ∃ A : Finset ι, ∀ i ∉ A, Commute (H i) x

omit [DecidableEq ι] sk sep hw hv rate in
theorem stable (w : ι → ℝ) {A T : Finset ι} {x : E} (hx : ∀ i ∉ A, Commute (H i) x)
    (sub : A ⊆ T) : weight H w T x = weight H w A x := by
  symm
  apply Finset.sum_subset sub
  intro i _ hi
  simp [bracket,(hx i hi).eq]

variable (proper : ∀ k : ℝ, ∃ B : Finset ι, ∀ i ∉ B, k ≤ w i)
include proper

theorem local_cauchy {x : E} (hx : Local H x) (t : ℝ) :
    CauchySeq (fun S => flow (volume H S) t x) := by
  obtain ⟨A,hA⟩ := hx
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let C := weight H w A x * Real.exp (v * |t|) * |t|
  obtain ⟨k,hk⟩ := exists_gt (max 0 (C/(ε/2)))
  have kp := (le_max_left _ _).trans_lt hk
  have small : C / k < ε/2 := by
    rw [div_lt_iff₀ kp, mul_comm]
    exact (div_lt_iff₀ (half_pos hε)).mp ((le_max_right _ _).trans_lt hk)
  obtain ⟨B,hB⟩ := proper k
  have est (S T : Finset ι) (hs : A ∪ B ⊆ S) (ht : S ⊆ T) :
      dist (flow (volume H T) t x) (flow (volume H S) t x) < ε/2 := by
    have tail : ∀ i ∈ T \ S, k ≤ w i := fun i hi => hB i fun h =>
      (Finset.mem_sdiff.mp hi).2 (hs (Finset.mem_union_right _ h))
    have e := compare_volumes sk sep hw hv rate S T ht x t kp tail
    rw [stable w hA ((Finset.union_subset_iff.mp hs).1.trans ht)] at e
    exact e.trans_lt small
  refine ⟨A ∪ B,fun S hs T ht => ?_⟩
  refine (dist_triangle _ (flow (volume H (S ∪ T)) t x) _).trans_lt ?_
  rw [dist_comm]
  exact (add_lt_add (est S _ hs Finset.subset_union_left)
    (est T _ ht Finset.subset_union_right)).trans_eq (add_halves _)

variable (dense : Dense {x | Local H x})
include dense

theorem cauchy (x : E) (t : ℝ) :
    CauchySeq (fun S => flow (volume H S) t x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨y,hy,e⟩ := Metric.mem_closure_iff.mp (dense x) (ε/4) (by positivity)
  obtain ⟨A,hA⟩ := Metric.cauchySeq_iff.mp
    (local_cauchy sk sep hw hv rate proper hy t) (ε/2) (by positivity)
  refine ⟨A,fun S hs T ht => ?_⟩
  refine (dist_triangle4_right _ _ (flow (volume H S) t y) (flow (volume H T) t y)).trans_lt ?_
  rw [flow_dist (skew sk S),flow_dist (skew sk T)]
  linarith only [e,hA S hs T ht]

/-- The thermodynamic limit exists along the directed net of all finite
volumes. It is an isometric group, independent of any chosen exhaustion. -/
theorem dynamics :
    ∃ τ : ℝ → E → E,
      (∀ t x, Tendsto (fun S => flow (volume H S) t x) atTop (𝓝 (τ t x))) ∧
      (∀ x, τ 0 x = x) ∧ (∀ s t x, τ (s+t) x = τ s (τ t x)) ∧
      ∀ t x y, dist (τ t x) (τ t y) = dist x y := by
  choose τ lim using fun (t : ℝ) (x : E) =>
    cauchySeq_tendsto_of_complete (cauchy sk sep hw hv rate proper dense x t)
  refine ⟨τ,lim,fun x => tendsto_nhds_unique (lim 0 x) ?_,?_,?_⟩
  · simp only [flow_zero]
    exact tendsto_const_nhds
  · intro s t x
    have d := (lim (s+t) x).dist (lim s (τ t x))
    apply dist_eq_zero.mp
    refine tendsto_nhds_unique d ?_
    simp only [flow_add,flow_dist (skew sk _)]
    exact tendsto_iff_dist_tendsto_zero.mp (lim t x)
  · intro t x y
    apply tendsto_nhds_unique ((lim t x).dist (lim t y))
    simp only [flow_dist (skew sk _)]
    exact tendsto_const_nhds

omit dense proper in
theorem truncation {A S : Finset ι} {x y : E} {k t : ℝ}
    (hx : ∀ i ∉ A, Commute (H i) x) (hk : 0 < k) (hs : ∀ i ∉ S, k ≤ w i)
    (lim : Tendsto (fun T => flow (volume H T) t x) atTop (𝓝 y)) :
    dist y (flow (volume H S) t x) ≤ weight H w A x * Real.exp (v*|t|) * |t| / k := by
  apply le_of_tendsto (lim.dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (A ∪ S)] with T hT
  obtain ⟨ha,hsub⟩ := Finset.union_subset_iff.mp hT
  have e := compare_volumes sk sep hw hv rate S T hsub x t hk
    (fun i hi => hs i (Finset.mem_sdiff.mp hi).2)
  rwa [stable w hx ha] at e

omit dense in
/-- When wᵢ = exp(μ dᵢ), cutting at k = exp(μ r) yields exponential
suppression outside the cone. The probe may be any observable commuting
with the input and the interaction terms inside the cut. -/
theorem lieb_robinson {A : Finset ι} {x y : E} {k t : ℝ}
    (hx : ∀ i ∉ A, Commute (H i) x) (hk : 0 < k)
    (lim : Tendsto (fun T => flow (volume H T) t x) atTop (𝓝 y))
    (B : E) (start : Commute B x) (farAway : ∀ i, w i < k → Commute B (H i)) :
    ‖bracket B y‖ ≤ 2*‖B‖ * (weight H w A x * Real.exp (v*|t|) * |t| / k) := by
  classical
  obtain ⟨D,hD⟩ := proper k
  let S := D.filter fun i => w i < k
  have tail : ∀ i ∉ S, k ≤ w i := by
    intro i hi
    by_cases h : i ∈ D
    · exact le_of_not_gt (fun e => hi (Finset.mem_filter.mpr ⟨h,e⟩))
    · exact hD i h
  have ctr : Commute B (volume H S) :=
    Commute.sum_right S H B (fun i hi => farAway i (Finset.mem_filter.mp hi).2)
  have ce : Commute B (flow (volume H S) t x) :=
    (((ctr.smul_right t).exp_right).mul_right start).mul_right
      ((ctr.neg_right.smul_right t).exp_right)
  have e : bracket B y = bracket B (y - flow (volume H S) t x) := by
    unfold bracket
    rw [mul_sub, sub_mul,ce.eq]
    abel
  rw [e]
  refine (bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← dist_eq_norm]
  exact truncation sk sep hw hv rate hx hk tail lim

omit sk sep hw hv rate dense proper in
/-- A finite degree D, interaction norm at most J, and range R in the
distance coordinate give velocity coefficient 2 D J exp(μ R). -/
theorem finite_range {D : ℕ} {J μ R : ℝ} (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (d : ι → ℝ) (degree : ∀ (T : Finset ι) (j : ι), (T.filter (fun i => j ∈ N i)).card ≤ D)
    (range : ∀ i j, j ∈ N i → d i ≤ R + d j) (strength : ∀ i, ‖H i‖ ≤ J) :
    Rate H N (fun i => Real.exp (μ*d i)) (D * (Real.exp (μ*R) * (2*J))) := by
  intro T j
  let F := T.filter (fun i => j ∈ N i)
  calc
    _ ≤ ∑ _i ∈ F, Real.exp (μ * (R + d j)) * (2 * J) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (range i j (Finset.mem_filter.mp hi).2) hμ))
        (mul_le_mul_of_nonneg_left (strength i) zero_le_two) (by positivity) (by positivity)
    _ = (F.card : ℝ) * (Real.exp (μ*R) * (2*J)) * Real.exp (μ*d j) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_add,Real.exp_add]
      ring
    _ ≤ _ := by
      have e : (F.card : ℝ) ≤ D := by exact_mod_cast degree T j
      gcongr

omit dense sep hw hv rate proper [DecidableEq ι] in
theorem observables {τ : ℝ → E → E}
    (lim : ∀ t x, Tendsto (fun S => flow (volume H S) t x) atTop (𝓝 (τ t x)))
    (t : ℝ) (x y : E) (c : ℂ) :
    τ t (x+y) = τ t x + τ t y ∧ τ t (c • x) = c • τ t x ∧
    τ t (x*y) = τ t x * τ t y ∧ τ t (star x) = star (τ t x) ∧ τ t 1 = 1 := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℂ E
  have u (S : Finset ι) : exp (t • volume H S) ∈ unitary E :=
    exp_mem_unitary_of_mem_skewAdjoint (by rw [skewAdjoint.mem_iff]; simp [skew sk])
  have f (S : Finset ι) (a : E) : flow (volume H S) t a =
      exp (t • volume H S) * a * star (exp (t • volume H S)) := by
    simp [flow,star_exp,skew sk]
  refine ⟨tendsto_nhds_unique (lim t _) ?_,tendsto_nhds_unique (lim t _) ?_,
    tendsto_nhds_unique (lim t _) ?_,tendsto_nhds_unique (lim t _) ?_,
    tendsto_nhds_unique (lim t _) ?_⟩
  · exact ((lim t x).add (lim t y)).congr' (Eventually.of_forall
      fun S => by simp only [flow,mul_add,add_mul])
  · exact ((lim t x).const_smul c).congr' (Eventually.of_forall
      fun S => by simp only [flow,mul_smul_comm,smul_mul_assoc])
  · refine ((lim t x).mul (lim t y)).congr' (Eventually.of_forall fun S => ?_)
    simp only [f,mul_assoc]
    rw [← mul_assoc (star _) (exp _),Unitary.star_mul_self_of_mem (u S),one_mul]
  · exact (lim t x).star.congr' (Eventually.of_forall
      fun S => by simp only [f,star_mul,star_star,mul_assoc])
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun S => ?_)
    exact (by rw [f,mul_one,Unitary.mul_star_self_of_mem (u S)] : (1:E) = flow (volume H S) t 1)

omit proper in
theorem strong_continuity (unit : ∀ i, 1 ≤ w i) {τ : ℝ → E → E}
    (lim : ∀ t x, Tendsto (fun S => flow (volume H S) t x) atTop (𝓝 (τ t x)))
    (group : ∀ s t x, τ (s+t) x = τ s (τ t x))
    (iso : ∀ t x y, dist (τ t x) (τ t y) = dist x y) (x : E) :
    Continuous (fun t => τ t x) := by
  have small (y : E) (hy : Local H y) : Tendsto (fun t => dist (τ t y) y) (𝓝 0) (𝓝 0) := by
    obtain ⟨A,hA⟩ := hy
    let b := fun t : ℝ => weight H w A y * Real.exp (v * |t|) * |t| / 1
    have e : Continuous b := by unfold b; fun_prop
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := b) (Eventually.of_forall fun t => ?_) ?_
    · simpa [b,flow,volume] using truncation sk sep hw hv rate (S := ∅) hA
        one_pos (fun i _ => unit i) (lim t y)
    · simpa [b] using e.continuousAt (x := 0) |>.tendsto
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp (dense x) (ε/4) (by positivity)
  obtain ⟨δ,hδ,hb⟩ := Metric.tendsto_nhds_nhds.mp (small y hy) (ε/2) (by positivity)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  have e := hb (show dist (s-t) 0 < δ by rwa [dist_zero_right,← dist_eq_norm])
  rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg] at e
  have e' : dist (τ s y) (τ t y) < ε/2 := by
    rw [← iso t,← group,add_sub_cancel] at e
    exact e
  refine (dist_triangle4_right _ _ (τ s y) (τ t y)).trans_lt ?_
  rw [iso,iso]
  linarith

end
end Theory.SpinPropagation
