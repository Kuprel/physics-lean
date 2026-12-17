import FromAxioms.SchwingerApprox

/-!
# Full-sequence limit of the joint Schwinger distributions

The tensor approximation and the growth estimate apply before the
cutoffs are removed. They also control tests pulled back by a common
Euclidean motion and a permutation of the field positions.
-/
namespace FromAxioms.SchwingerFunctions
open Finset Filter Topology
open BulkDistribution (Plane Test Φ)
open BulkState (state)
open SmearFourth (Weak)
open GreenLimit (Rotation)
open PowerClustering (gauss)
open FreeKernel (act pull)
open SchwingerGrowth SchwingerApprox
open scoped SchwartzMap
noncomputable section
variable {k : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

structure Frame (k : ℕ) where
  R : Rotation
  a : Plane
  σ : Equiv.Perm (Fin k)

def origin (k : ℕ) : Frame k := ⟨PatchLimit.identity,0,Equiv.refl _⟩

def move (T : Frame k) (x : Points k) : Points k := fun i => act T.R (x (T.σ i) - T.a)

theorem origin_apply (x : Points k) : move (origin k) x = x := by
  funext i
  change x i - 0 = x i
  rw [sub_zero]

def cost (T : Frame k) := 1 + ‖T.a‖ + ‖(act T.R).symm.toContinuousLinearMap‖

theorem cost_pos (T : Frame k) : 0 < cost T := by unfold cost; positivity

theorem distortion (T : Frame k) (x : Points k) : 1+‖x‖ ≤ cost T * (1+‖move T x‖) := by
  let B := (act T.R).symm.toContinuousLinearMap
  have a : ‖x‖ ≤ ‖B‖ * ‖move T x‖ + ‖T.a‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    obtain ⟨j,rfl⟩ := T.σ.surjective i
    have e : B (move T x j) + T.a = x (T.σ j) := by
      change (act T.R).symm (act T.R _) + _ = _
      rw [ContinuousLinearEquiv.symm_apply_apply,sub_add_cancel]
    rw [← e]
    exact (norm_add_le _ _).trans (add_le_add_left ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))) _)
  unfold cost
  change _ ≤ (1+‖T.a‖+‖B‖) * _
  linarith only [a,norm_nonneg B,norm_nonneg (move T x),mul_nonneg (norm_nonneg T.a)
    (norm_nonneg (move T x))]

theorem add (n : ℕ) (F G : Points k → ℝ) :
    sample t n (fun x => F x + G x) = sample t n F + sample t n G := by
  simp only [sample,mul_add,add_mul,sum_add_distrib]

theorem scale (n : ℕ) (a : ℝ) (F : Points k → ℝ) :
    sample t n (fun x => a * F x) = a * sample t n F := by
  rw [sample,sample,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def apply (t : ℝ) (F : Points k → ℝ) (T : Frame k) (n : ℕ) := sample t n (F ∘ move T)

include ht hs in
theorem products (f : Fin k → Test) (T : Frame k) :
    Tendsto (apply t (tensor (fun i => f i)) T) atTop (𝓝 (state ht (∏ i, Φ ht (f i)))) := by
  let g := fun i => BulkTransport.translate T.a (pull T.R (f (T.σ.symm i)))
  have h : tensor (fun i => ⇑(f i)) ∘ move T = tensor (fun i => ⇑(g i)) := by
    funext x
    rw [Function.comp_apply,tensor,tensor,← Equiv.prod_comp T.σ (fun i => g i (x i))]
    simp only [g,Equiv.symm_apply_apply]
    rfl
  have a := BulkRotation.limit ht hs univ g PatchLimit.identity
  have e : state ht (∏ i, Φ ht (g i)) = state ht (∏ i, Φ ht (f i)) :=
    (BulkRotation.euclidean ht hs univ (fun i => f (T.σ.symm i)) T.R T.a).trans
      (congrArg (state ht) (Equiv.prod_comp T.σ.symm (fun i => Φ ht (f i))))
  rw [e] at a
  unfold apply
  rw [h]
  simp_rw [agrees ht]
  exact a

include ht hs in
theorem simple {G : Points k → ℝ} (h : Sums Local G) :
    ∃ l, ∀ T, Tendsto (apply t G T) atTop (𝓝 l) := by
  induction h with
  | pure f p =>
    let g (i : Fin k) : Test := (p i).2.toSchwartzMap (p i).1
    exact ⟨_,products ht hs g⟩
  | add _ _ a b =>
    obtain ⟨l,h⟩ := a
    obtain ⟨m,g⟩ := b
    exact ⟨l+m,fun T => ((h T).add (g T)).congr fun n => (add n _ _).symm⟩
  | scale a _ b =>
    obtain ⟨l,h⟩ := b
    exact ⟨a*l,fun T => ((h T).const_mul a).congr fun n => (scale n _ _).symm⟩

def price (T : Frame k) := cost T ^ (4*k) * gauss 512 k

theorem price_nn (T : Frame k) : 0 ≤ price T :=
  mul_nonneg (pow_nonneg (cost_pos _).le _) (PowerClustering.gpos (by norm_num) _)

include ht in
theorem bound (T : Frame k) (n : ℕ) {F G : Points k → ℝ}
    {δ : ℝ} (p : 0 < δ) (h : ∀ x, (1+‖x‖)^(4*k) * |F x - G x| ≤ δ) :
    dist (apply t F T n) (apply t G T n) ≤ δ * price T := by
  have a (x : Points k) : |F (move T x) - G (move T x)| ≤
      δ * cost T ^ (4*k) * majorant x := by
    let y := move T x
    have b : (1+‖x‖)^(4*k) * |F y - G y| ≤ δ * cost T ^ (4*k) := by
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (distortion T x) (4*k)) (abs_nonneg _)).trans ?_
      rw [mul_pow,mul_assoc,mul_comm δ]
      exact mul_le_mul_of_nonneg_left (h y) (pow_nonneg (cost_pos T).le _)
    refine (le_mul_of_one_le_left (abs_nonneg _) (comparison x)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right b (majorant_pos x).le
  have e := domination ht (F := fun x => F (move T x) - G (move T x))
    (mul_nonneg p.le (pow_nonneg (cost_pos T).le _)) a n
  rw [Real.dist_eq,price,← mul_assoc]
  simpa only [apply,sample,Function.comp_apply,mul_sub,sub_mul,sum_sub_distrib] using e

include ht hs in
theorem common (F : Joint k) : ∃ l, ∀ T, Tendsto (apply t F T) atTop (𝓝 l) := by
  refine PatchLimit.shared (origin k) _ ?_
  intro R S ε p
  let M := 1 + (price R + price S)
  have a := price_nn R
  have b := price_nn S
  have z : 0 < M := by unfold M; positivity
  let δ := ε/2 / M
  have q : 0 < δ := div_pos (half_pos p) z
  obtain ⟨G,g,h⟩ := approximate F (4*k) q
  obtain ⟨l,u⟩ := simple ht hs g
  have v (T : Frame k) (r : price T ≤ M) :
      ∀ᶠ n in atTop, dist (apply t F T n) l < ε := by
    filter_upwards [Metric.tendsto_nhds.mp (u T) _ (half_pos p)] with n hn
    have j := (bound ht T n (F := F) (G := G) q h).trans
      ((mul_le_mul_of_nonneg_left r q.le).trans_eq (div_mul_cancel₀ (ε/2) z.ne'))
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt j hn).trans_eq (add_halves ε))
  exact ⟨l,v R (by unfold M; linarith),v S (by unfold M; linarith)⟩

def value (t : ℝ) (F : Points k → ℝ) := limUnder atTop (fun n => sample t n F)

theorem at_origin (t : ℝ) (F : Points k → ℝ) :
    apply t F (origin k) = fun n => sample t n F := by
  funext n
  rw [apply,show move (origin k) = id from funext origin_apply,Function.comp_id]

include ht hs in
theorem limit (F : Joint k) (T : Frame k) :
    Tendsto (apply t F T) atTop (𝓝 (value t F)) := by
  obtain ⟨l,a⟩ := common ht hs F
  have h : Tendsto (fun n => sample t n F) atTop (𝓝 l) := by
    simpa only [at_origin] using a (origin k)
  rw [value,h.limUnder_eq]
  exact a T

include ht hs in
theorem converges (F : Joint k) : Tendsto (fun n => sample t n F) atTop (𝓝 (value t F)) := by
  simpa only [at_origin] using limit ht hs F (origin k)

include ht hs in
theorem estimate (F : Joint k) :
    |value t F| ≤ Real.exp 8192 * (k.factorial:ℝ)^2 * seminorm F :=
  le_of_tendsto (converges ht hs F).abs (Eventually.of_forall (uniform ht F))

def distribution (k : ℕ) : Joint k →L[ℝ] ℝ := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun F => value t F) ?_ ?_ ?_
  · intro F G
    exact tendsto_nhds_unique (converges ht hs (F+G))
      (((converges ht hs F).add (converges ht hs G)).congr
        fun n => (add (t := t) n F G).symm)
  · intro a F
    exact tendsto_nhds_unique (converges ht hs (a • F))
      (((converges ht hs F).const_mul a).congr fun n => (scale (t := t) n a F).symm)
  · refine ⟨Finset.Iic (4*k,0),Real.exp 8192 * (k.factorial:ℝ)^2,by positivity,fun F => ?_⟩
    rw [Real.norm_eq_abs]
    exact estimate ht hs F

theorem covariance (F : Joint k) (T : Frame k) :
    Tendsto (fun n => sample t n (F ∘ move T)) atTop (𝓝 (distribution ht hs k F)) :=
  limit ht hs F T

theorem restriction (f : Fin k → Test) (F : Joint k)
    (e : ∀ x, F x = ∏ i, f i (x i)) :
    distribution ht hs k F = state ht (∏ i, Φ ht (f i)) := by
  have h : (F : Points k → ℝ) = tensor (fun i => f i) := funext e
  have g := covariance ht hs F (origin k)
  rw [h] at g
  exact tendsto_nhds_unique g (products ht hs f (origin k))

end
end FromAxioms.SchwingerFunctions
