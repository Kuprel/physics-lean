import math.SchwingerBlocks

/-!
# Reflection positivity for joint tests of arbitrary degree

Cut off each time coordinate inside the future after approximating
the kernel. The strip lost at the boundary has small weighted norm
because the original test vanishes when any time is zero.
-/
namespace Theory.SchwingerPositive
open Filter Topology Finset
open BulkDistribution (Plane Test)

open PlaneReflection (θ FutureTest Poly)

open SchwingerGrowth (Points Joint sample tensor)
open SchwingerBlocks (Fits pair Reads W δ)
open SchwingerFunctions (value)
open SchwingerApprox (Sums Local Smooth)
open scoped ContDiff
noncomputable section

variable {k l : ℕ} {t : ℝ}

def Future (F : Joint k) := ∀ x, F x ≠ 0 → ∀ i, 0 < (x i).1

def Forward (f : Plane → ℝ) := Local f ∧ ∀ z, z.1 < 0 → f z = 0

theorem mask {F : Joint k} (h : Future F) {ε : ℝ} (p : 0 < ε) :
    ∃ b : Fin k → Plane → ℝ,
      (∀ i, Smooth (b i)) ∧ (∀ i z, z.1 < 0 → b i z = 0) ∧
      (∀ x, tensor b x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ x, ε ≤ (1+‖x‖)^(4*k) * |F x| → tensor b x = 1 := by
  let K := {x : Points k | ε ≤ (1+‖x‖)^(4*k) * |F x|}
  have c : IsCompact K := by
    obtain ⟨r,_,a⟩ := SchwingerApprox.tail F (4*k) (half_pos p)
    apply (isCompact_closedBall (0:Points k) r).of_isClosed_subset
      (isClosed_le continuous_const (by fun_prop))
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun e => (half_lt_self p).not_ge (le_trans hx (a _ e))
  have q (i : Fin k) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, d ≤ (x i).1 := by
    rcases K.eq_empty_or_nonempty with a|a
    · exact ⟨1,zero_lt_one,by simp [a]⟩
    obtain ⟨x,hx,u⟩ := c.exists_isMinOn a (f := fun x => (x i).1) (by fun_prop)
    have v : F x ≠ 0 := by
      intro e
      have y : ε ≤ (1+‖x‖)^(4*k) * |F x| := hx
      rw [e,abs_zero,mul_zero] at y
      exact p.not_ge y
    exact ⟨_,h x v i,fun _ hx => u hx⟩
  choose d z u using q
  let b (i : Fin k) (y : Plane) := Real.smoothTransition (y.1/d i)
  refine ⟨b,fun i => Real.smoothTransition.contDiff.comp (contDiff_fst.div_const _),
    fun i y a => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg a.le (z i).le),
    fun x => ⟨prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
      prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _)⟩,
    fun x hx => prod_eq_one fun i _ => ?_⟩
  exact Real.smoothTransition.one_of_one_le ((one_le_div (z i)).mpr (u i x hx))

theorem cut {G : Points k → ℝ} (h : Sums Local G) {b : Fin k → Plane → ℝ}
    (u : ∀ i, Smooth (b i)) (v : ∀ i z, z.1 < 0 → b i z = 0) :
    Sums Forward (fun x => G x * tensor b x) := by
  induction h with
  | add _ _ a c => simp_rw [add_mul]; exact a.add c
  | scale r _ a => simp_rw [mul_assoc]; exact a.scale r
  | pure f p =>
    rw [show (fun x => tensor f x * tensor b x) =
      tensor (fun i x => f i x * b i x) by funext x; simp only [tensor,prod_mul_distrib]]
    exact Sums.pure _ (fun i => ⟨⟨ContDiff.mul (p i).1 (u i),(p i).2.mul_right⟩,
      fun z hz => by simp only [v i z hz,mul_zero]⟩)

theorem approximate {F : Joint k} (h : Future F) (m : ℕ) :
    ∃ G : Points k → ℝ, Sums Forward G ∧ ∀ x, |F x - G x| ≤ δ m * W x := by
  have p := half_pos (SchwingerBlocks.dpos m)
  obtain ⟨b,u,v,z,y⟩ := mask h p
  obtain ⟨G,g,a⟩ := SchwingerApprox.approximate F (4*k) p
  refine ⟨fun x => G x * tensor b x,cut g u v,fun x => ?_⟩
  refine (le_mul_of_one_le_left (abs_nonneg _) (SchwingerBlocks.radial x)).trans ?_
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (SchwingerBlocks.wpos x).le
  have e : (1+‖x‖)^(4*k) * |F x * (1-tensor b x)| ≤ δ m / 2 := by
    rcases le_total (δ m/2) ((1+‖x‖)^(4*k) * |F x|) with r|r
    · simpa [y x r] using p.le
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (z x).2)]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (sub_le_self _ (z x).1)) (by positivity)).trans r
  have d : (1+‖x‖)^(4*k) * |(F x-G x)*tensor b x| ≤ δ m/2 := by
    rw [abs_mul,abs_of_nonneg (z x).1]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (z x).2) (by positivity)).trans (a x)
  rw [show F x - G x * tensor b x = F x * (1-tensor b x) + (F x-G x)*tensor b x by ring]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans
    (by rw [mul_add]; exact (add_le_add e d).trans_eq (add_halves _))

inductive Built : (Points k → ℝ) → Poly → Prop
  | pure (f : Fin k → FutureTest) : Built (tensor (fun i => (f i).val)) (∏ i, MvPolynomial.X (f i))
  | add {F G p q} : Built F p → Built G q → Built (fun x => F x + G x) (p+q)
  | scale (a : ℝ) {F p} : Built F p → Built (fun x => a * F x) (a • p)

theorem polynomial {F : Points k → ℝ} (a : Sums Forward F) : ∃ p, Built F p := by
  induction a with
  | pure f h =>
    let g (i) : FutureTest := ⟨(h i).1.2.toSchwartzMap (h i).1.1, (h i).2⟩
    exact ⟨_,Built.pure g⟩
  | add _ _ a b => exact ⟨_,a.choose_spec.add b.choose_spec⟩
  | scale r _ a => exact ⟨_,a.choose_spec.scale r⟩

theorem norm_flip (z : Plane) : ‖θ z‖ = ‖z‖ := by
  change ‖(-z.1,z.2)‖ = ‖z‖
  rw [Prod.norm_def,Prod.norm_def,norm_neg]

/-- Complex reflection form, with a complex joint test specified by its
real and imaginary parts and conjugation in the first argument. -/
def sesquilinear (t : ℝ) (F G : Joint k) (P Q : Joint l) : ℂ :=
  ⟨value t (pair F P θ 0) + value t (pair G Q θ 0),
   value t (pair F Q θ 0) - value t (pair G P θ 0)⟩

end
end Theory.SchwingerPositive
