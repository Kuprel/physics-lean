import FromAxioms.SchwingerBlocks

/-!
# Reflection positivity for joint tests of arbitrary degree

Cut off each time coordinate inside the future after approximating
the kernel. The strip lost at the boundary has small weighted norm
because the original test vanishes when any time is zero.
-/
namespace FromAxioms.SchwingerPositive
open Filter Topology Finset
open BulkDistribution (Plane Test Φ)
open BulkState (state)
open PlaneReflection (θ FutureTest Poly)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint sample tensor)
open SchwingerBlocks (Fits pair Reads W δ)
open SchwingerFunctions (value)
open SchwingerApprox (Sums Local Smooth)
open scoped ContDiff
noncomputable section

variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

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
      prod_le_one (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _)⟩,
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

def form (p q : Poly) :=
  state ht (PlaneReflection.reflected ht p * PlaneReflection.eval ht q)

include hs in
theorem matrix {F : Points k → ℝ} {G : Points l → ℝ} {p q : Poly}
    (h : Built F p) (v : Built G q) :
    Reads t (pair F G θ 0) (form ht p q) := by
  induction h with
  | add _ _ a b =>
    simp only [SchwingerBlocks.add_first,form,map_add,add_mul] at a b ⊢
    exact a.add b
  | scale r _ a =>
    simp only [SchwingerBlocks.scale_first,form,map_smul,smul_mul_assoc,smul_eq_mul] at a ⊢
    exact a.scale r
  | pure f =>
    induction v with
    | add _ _ a b =>
      simp only [SchwingerBlocks.add_second,form,map_add,mul_add] at a b ⊢
      exact a.add b
    | scale r _ a =>
      simp only [SchwingerBlocks.scale_second,form,map_smul,mul_smul_comm,smul_eq_mul] at a ⊢
      exact a.scale r
    | pure g =>
      have a := SchwingerBlocks.pure_pair ht hs (fun i => PlaneReflection.reflect (f i).val)
        (fun j => (g j).val) 0
      have e (x : Test) : BulkTransport.translate 0 x = x := by
        ext z; exact congrArg x (sub_zero z)
      simp only [e] at a
      simp only [form,PlaneReflection.reflected,PlaneReflection.eval,map_prod,MvPolynomial.aeval_X]
      exact a

theorem norm_flip (z : Plane) : ‖θ z‖ = ‖z‖ := by
  change ‖(-z.1,z.2)‖ = ‖z‖
  rw [Prod.norm_def,Prod.norm_def,norm_neg]

theorem finite {I : Type} [Fintype I] (p : I → Poly) :
    0 ≤ ∑ i, ∑ j, form ht (p i) (p j) := by
  rw [sum_comm]
  simpa only [map_sum,sum_mul,mul_sum,form] using PlaneReflection.positive ht (∑ i, p i)

include ht hs in
/-- Reflection positivity on a finite sequence of joint Schwartz kernels.
The degrees may differ, and degree zero includes the vacuum. -/
theorem positive {I : Type} [Fintype I] {d : I → ℕ}
    (F : ∀ i, Joint (d i)) (h : ∀ i, Future (F i)) :
    0 ≤ ∑ i, ∑ j, value t (pair (F i) (F j) θ 0) := by
  choose f a b using fun i m => approximate (h i) m
  choose p r using fun i m => polynomial (a i m)
  have c (i j : I) : Tendsto (fun m => form ht (p i m) (p j m)) atTop
      (𝓝 (value t (pair (F i) (F j) θ 0))) :=
    (SchwingerBlocks.paired ht (f := f i) (g := f j) (b i) (b j) norm_flip 0
      (fun m => matrix ht hs (r i m) (r j m))).2
  exact ge_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => c i j)
    (Eventually.of_forall fun m => finite ht (fun i => p i m))

theorem swap (p q : Poly) : form ht p q = form ht q p := by
  unfold form
  rw [← PlaneReflection.matching ht p,← PlaneReflection.matching ht q,mul_comm,
    mul_comm _ (PlaneReflection.eval ht p)]
  exact PositiveTime.symm ht _ _

include ht hs in
theorem symmetric (F : Joint k) (G : Joint l) (h : Future F) (v : Future G) :
    value t (pair F G θ 0) = value t (pair G F θ 0) := by
  choose f a b using fun m => approximate h m
  choose g c d using fun m => approximate v m
  choose p u using fun m => polynomial (a m)
  choose q w using fun m => polynomial (c m)
  have s := (SchwingerBlocks.paired ht (f := f) (g := g) b d norm_flip 0
    (fun m => matrix ht hs (u m) (w m))).2
  have r := (SchwingerBlocks.paired ht (f := g) (g := f) d b norm_flip 0
    (fun m => matrix ht hs (w m) (u m))).2
  exact tendsto_nhds_unique (s.congr fun m => swap ht (p m) (q m)) r

/-- Complex reflection form, with a complex joint test specified by its
real and imaginary parts and conjugation in the first argument. -/
def sesquilinear (t : ℝ) (F G : Joint k) (P Q : Joint l) : ℂ :=
  ⟨value t (pair F P θ 0) + value t (pair G Q θ 0),
   value t (pair F Q θ 0) - value t (pair G P θ 0)⟩

include ht hs in
theorem complex_positive {I : Type} [Fintype I] {d : I → ℕ}
    (F G : ∀ i, Joint (d i)) (h : ∀ i, Future (F i)) (v : ∀ i, Future (G i)) :
    let z := ∑ i, ∑ j, sesquilinear t (F i) (G i) (F j) (G j)
    0 ≤ z.re ∧ z.im = 0 := by
  dsimp only
  constructor
  · simp only [Complex.re_sum,sesquilinear,sum_add_distrib]
    exact add_nonneg (positive ht hs F h) (positive ht hs G v)
  simp only [Complex.im_sum,sesquilinear,sum_sub_distrib]
  rw [sub_eq_zero,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symmetric ht hs _ _ (h j) (v i)

end
end FromAxioms.SchwingerPositive
