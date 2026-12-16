import FromAxioms.LocalFieldState

/-!
# A fixed smooth displacement for the negative fourth cumulant

Take a compactly supported product of two ordinary smooth bump
functions. The observable pairs the lattice field against the
discrete massive operator applied to this fixed displacement.
-/
namespace FromAxioms.SmoothProbe
open QuarticLattice MassiveGreen PlateauProbe Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
noncomputable section
variable {n : ℕ}

def bump : ContDiffBump (0:ℝ) := ⟨1/2,3/2,by norm_num,by norm_num⟩

def profile (z : ℝ × ℝ) := bump z.1 * bump z.2

theorem smooth : ContDiff ℝ ∞ profile :=
  (bump.contDiff.comp contDiff_fst).mul (bump.contDiff.comp contDiff_snd)

theorem supported : HasCompactSupport profile := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (3/2))
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at hz
  by_cases a : 3/2 ≤ ‖z.1‖
  · exact mul_eq_zero_of_left (bump.zero_of_le_dist (by rwa [dist_zero_right])) _
  · have b : 3/2 ≤ ‖z.2‖ := le_of_not_ge fun h => hz (max_le (le_of_not_ge a) h)
    exact mul_eq_zero_of_right _ (bump.zero_of_le_dist (by rwa [dist_zero_right]))

def coord (i : Axis n) :=
  if i.val+(n+1) ≤ (n+1)*(n+1) then (i.val:ℝ) * spacing n - 1/2
  else ((i.val:ℝ) - (((n+1)*(n+1):ℕ):ℝ)) * spacing n - 1/2

def value (i : Axis n) := bump (3/2 - ramp i)
def field (n : ℕ) (i : Site n) := value i.1 * value i.2

theorem full (z : ℝ) (h : |z| ≤ 1/2) : bump z = 1 := by
  apply bump.one_of_mem_closedBall
  rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero]

theorem zero (z : ℝ) (h : 3/2 ≤ z) : bump z = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq,sub_zero]
  exact h.trans (le_abs_self _)

theorem sample_axis (hn : 2 ≤ n) (i : Axis n) : value i = bump (coord i) := by
  have p := spacing_pos n
  have q : ((n:ℝ)+1) * spacing n = 1 := mul_inv_cancel₀ (by positivity)
  have u : 3*(n+1) ≤ (n+1)*(n+1) := by nlinarith
  unfold coord value
  split
  next h =>
    by_cases a : i.val < n+1
    · rw [flat i a,full _ (by norm_num)]
      have b : (i.val:ℝ) ≤ n+1 := by exact_mod_cast (le_of_lt a)
      symm
      apply full
      rw [abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_right b p.le,q,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) p.le]
    by_cases b : i.val < 2*(n+1)
    · have e : height i + i.val = 2*(n+1) := by unfold height; omega
      have e' : (height i:ℝ) + i.val = 2*(n+1) := by exact_mod_cast e
      unfold ramp
      congr 1
      linarith only [q,congrArg (· * spacing n) e']
    · have e : height i = 0 := by unfold height; omega
      have d : 2*((n:ℝ)+1) ≤ i.val := by exact_mod_cast le_of_not_gt b
      rw [ramp,e,Nat.cast_zero,zero_mul,sub_zero,zero _ le_rfl]
      symm
      apply zero
      linarith only [q,mul_le_mul_of_nonneg_right d p.le]
  next h =>
    have e : height i + (n+1)*(n+1) = i.val + (n+1) := by unfold height; omega
    have e' : (height i:ℝ) + (((n+1)*(n+1):ℕ):ℝ) = i.val + ((n:ℝ)+1) := by exact_mod_cast e
    rw [← bump.neg (((i.val:ℝ) - (((n+1)*(n+1):ℕ):ℝ)) * spacing n - 1/2)]
    unfold ramp
    congr 1
    linarith only [q,congrArg (· * spacing n) e']

theorem sampling (hn : 2 ≤ n) (i : Site n) :
    field n i = profile (coord i.1,coord i.2) := by
  rw [field,sample_axis hn,sample_axis hn]
  rfl


theorem flat_value (i : Axis n) (hi : i.val < n+1) : value i = 1 := by
  rw [value,flat i hi]
  exact full _ (by norm_num)

theorem plateau (n : ℕ) : Plateau (field n) := by
  intro i
  unfold field
  rw [flat_value _ i.1.isLt,flat_value _ i.2.isLt,mul_one]

theorem bounded (i : Site n) : |field n i| ≤ 1 := by
  unfold field value
  rw [abs_of_nonneg (mul_nonneg bump.nonneg bump.nonneg)]
  exact mul_le_one₀ bump.le_one bump.nonneg bump.le_one

variable {K : ℝ≥0}

theorem slope (h : LipschitzWith K bump) (i j : Axis n) :
    |value i - value j| ≤ K * |ramp i - ramp j| := by
  have e := h.dist_le_mul (3/2-ramp j) (3/2-ramp i)
  rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm (bump _)] at e
  exact e

theorem size (h : LipschitzWith K bump) (i : Axis n) :
    |value i| ≤ K * |ramp i| := by
  have e := h.dist_le_mul (3/2-ramp i) (3/2)
  rw [Real.dist_eq,Real.dist_eq,zero _ le_rfl,sub_zero,sub_right_comm,
    sub_self,zero_sub,abs_neg] at e
  exact e

theorem compare (h : LipschitzWith K bump) (i : Site n) :
    |field n i| ≤ (K:ℝ)^2 * |shape n i| := by
  rw [field,shape,abs_mul,abs_mul,sq,mul_mul_mul_comm]
  exact mul_le_mul (size h _) (size h _) (abs_nonneg _) (by positivity)

theorem compare_edge (h : LipschitzWith K bump) (e : Bond n) :
    |diff (field n) e| ≤ (K:ℝ)^2 * |diff (shape n) e| := by
  unfold diff field shape nextSite neighbor
  split
  · simp only [← sub_mul,abs_mul]
    rw [sq,mul_mul_mul_comm]
    exact mul_le_mul (slope h _ _) (size h _) (abs_nonneg _) (by positivity)
  · simp only [← mul_sub,abs_mul]
    rw [sq,mul_mul_mul_comm]
    exact mul_le_mul (size h _) (slope h _ _) (abs_nonneg _) (by positivity)

private theorem square {a b c : ℝ} (h : |a| ≤ c * |b|) :
    a*a ≤ c^2 * (b*b) := by
  simpa only [mul_pow,sq_abs,← sq] using pow_le_pow_left₀ (abs_nonneg _) h 2

open Matrix in
theorem variance (h : LipschitzWith K bump) (n : ℕ) :
    Var[probe n 1 (field n); law n 1] ≤ ((K:ℝ)^2)^2 * 45 := by
  let f := field n
  let P := probe n 1 f
  have b : Var[P; law n 1] = f ⬝ᵥ (precision n 1 *ᵥ f) := by
    rw [← covariance_self P.measurable.aemeasurable,← LocalQuartic.pairing (by norm_num) f P]
    change (∑ i, (f ᵥ* precision n 1) i • EuclideanSpace.proj i) (LocalQuartic.vector f) = _
    rw [_root_.sum_apply,Matrix.dotProduct_mulVec]
    rfl
  rw [show Var[probe n 1 (field n); law n 1] = _ from b,
    precision,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial,vecMul_transpose,gradient_eq,one_mul]
  have a := sum_le_sum (s := univ) (fun i : Site n => fun _ => square (compare h i))
  have r := sum_le_sum (s := univ) (fun e : Bond n => fun _ => square (compare_edge h e))
  rw [← Finset.mul_sum] at a r
  have u := mul_le_mul_of_nonneg_left a (sq_nonneg (spacing n))
  rw [mul_left_comm] at u
  exact (add_le_add u r).trans (by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((add_le_add (mass_bound n) (kinetic n)).trans
      (by norm_num)) (sq_nonneg _))



open LocalFieldState
open QuarticTori (sizes)
open SchwingerLimit Filter Topology

theorem lipschitz : ∃ K, LipschitzWith K bump :=
  ContDiff.lipschitzWith_of_hasCompactSupport bump.hasCompactSupport
    (bump.contDiff (n := 1)) (by simp)

def observable : observables := ⟨_,gaussian (fun n => probe n 1 (field n))
  (variance lipschitz.choose_spec)⟩

theorem sampled :
    ∀ᶠ n in sizes, observable.val n =
      ⇑(probe n 1 (fun i => profile (coord i.1,coord i.2))) := by
  filter_upwards [(eventually_ge_atTop 2).filter_mono QuarticTori.large] with n hn
  change ⇑(probe n 1 (field n)) = _
  rw [show field n = _ from funext (sampling hn)]

theorem mean_zero {t : ℝ} (ht : 0 ≤ t) : state ht observable = 0 := by
  have e : eval t observable = fun _ => 0 := by
    funext n
    have h : GaussianVertex.Centered (free n) := QuarticLattice.centered n 1
    have a := (model n).centered (probe n 1 (field n)) h t
    simp only [QuarticGibbs.Grid.moment,pow_one] at a
    exact a
  have p := LocalFieldState.tendsto ht observable
  rw [e] at p
  exact tendsto_nhds_unique p tendsto_const_nhds

theorem overlap (n : ℕ) : 1 ≤ ∑ i, patch n i * field n i ^ 4 := by
  rw [← BoundedInteraction.area n]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ univ.map (QuarticLattice.square n)
  · obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    exact (show BoundedInteraction.tile n _ ≤ patch n (QuarticLattice.square n k) from
      le_max_left _ _).trans (le_mul_of_one_le_right ((LocalFieldState.area n).nonneg _)
        (one_le_pow₀ (plateau n k)))
  · rw [show BoundedInteraction.tile n i = 0 by simp [BoundedInteraction.tile,hi]]
    exact mul_nonneg ((LocalFieldState.area n).nonneg i) (by positivity)

/-- Connected response at a fixed smooth profile, with no selection
of a different subsequence for different correlations. -/
theorem strict :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, ∀ ht : 0 < t, t ≤ δ →
      state ht.le observable = 0 ∧
      state ht.le (observable^4) - 3 * (state ht.le (observable^2))^2 ≤ -12*t ∧ -12*t < 0 := by
  obtain ⟨δ,hδ,r⟩ := BoundedInteraction.uniform (show (0:ℝ) < 2 by norm_num)
  refine ⟨δ,hδ,fun t ht hu => ⟨mean_zero ht.le,?_,mul_neg_of_neg_of_pos (by norm_num) ht⟩⟩
  apply le_of_tendsto ((LocalFieldState.tendsto ht.le (observable^4)).sub
    (((LocalFieldState.tendsto ht.le (observable^2)).pow 2).const_mul 3))
  exact Eventually.of_forall (fun n => r le_rfl (LocalFieldState.area n)
    (fun i => bounded i) (overlap n) ht hu)


end
end FromAxioms.SmoothProbe
