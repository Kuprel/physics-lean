import math.FiniteTube
import math.SchwartzEdge

/-!
# Tempered boundary values in finitely many relative times

Take a common imaginary depth in every coordinate. The sup norm keeps
each coordinate in the lower half-plane on the ball used to estimate
the derivative. The boundary theorem acts on a single joint Schwartz
test, with no restriction to products of one-variable functions.
-/
namespace Theory.FiniteEdge
open HeatWords (domain)
open FiniteTube (Bound open_domain)
open SchwartzEdge Set Complex Metric Filter Topology MeasureTheory
open scoped SchwartzMap
noncomputable section

variable {ι : Type} [Fintype ι]

abbrev Test (ι : Type) [Fintype ι] := 𝓢(ι → ℝ,ℂ)

def embed : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => ofRealCLM.comp (ContinuousLinearMap.proj i)

def dir : ι → ℝ := fun _ => 1
def normal : ι → ℂ := (-I) • embed dir
def point (y : ℝ) (x : ι → ℝ) := embed x + y • normal
def slice (W : (ι → ℂ) → ℂ) (y : ℝ) (x : ι → ℝ) := W (point y x)

omit [Fintype ι] in
theorem coords (y : ℝ) (x : ι → ℝ) (i : ι) :
    point y x i = x i-y*I := by
  simp [point,normal,dir,embed,real_smul,sub_eq_add_neg]

omit [Fintype ι] in
theorem mem {y : ℝ} (hy : 0 < y) (x : ι → ℝ) : point y x ∈ domain ι := by
  intro i
  simp [HeatBoundary.lower,coords,hy]

theorem dir_bound : ‖embed (dir : ι → ℝ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp [embed,dir]

theorem size {y : ℝ} (hy : 0 < y) (x : ι → ℝ) : ‖point y x‖ ≤ ‖x‖+y := by
  have a : ‖embed x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    simpa [embed] using norm_le_pi_norm x i
  have b : ‖(normal : ι → ℂ)‖ ≤ 1 := by
    rw [normal,norm_smul,norm_neg,norm_I,one_mul]
    exact dir_bound
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hy]
  exact add_le_add a (mul_le_of_le_one_right hy.le b)

variable {W : (ι → ℂ) → ℂ} {d : ℕ}

theorem horizontal (h : DifferentiableOn ℂ W (domain ι)) {y : ℝ} (hy : 0 < y) (x : (ι → ℝ)) :
    HasFDerivAt (slice W y)
      (((fderiv ℂ W (point y x)).restrictScalars ℝ).comp embed) x := by
  have a := (h.differentiableAt (open_domain.mem_nhds (mem hy x))).hasFDerivAt
  exact (a.restrictScalars ℝ).comp x (embed.hasFDerivAt.add_const (y • normal))

theorem vertical (h : DifferentiableOn ℂ W (domain ι)) {y : ℝ} (hy : 0 < y) (x : (ι → ℝ)) :
    HasDerivAt (fun t => slice W t x) (-I*tangent dir (slice W) y x) y := by
  have a := (h.differentiableAt (open_domain.mem_nhds (mem hy x))).hasFDerivAt
  have j : HasDerivAt (fun s : ℝ => point s x) normal y := by
    have u := ((hasDerivAt_id' y).smul_const normal).const_add (embed x)
    rw [one_smul] at u
    exact u
  have b := (a.restrictScalars ℝ).comp_hasDerivAt y j
  rw [tangent,(horizontal h hy x).fderiv]
  change HasDerivAt _ (-I*(fderiv ℂ W (point y x) (embed dir))) y
  rw [← smul_eq_mul,← map_smul]
  exact b

theorem weight_bound (d : ℕ) (x : (ι → ℝ)) {z : (ι → ℂ)} (b : ‖z‖ ≤ ‖x‖+3) :
    (1+‖z‖)^d ≤ 5^d * weight d x := by
  rcases le_total ‖x‖ 1 with a|a
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖z‖ ≤ 5) d).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖z‖ ≤ 5*‖x‖) d).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem close {r y : ℝ} (u : 2*r ≤ y) (x : (ι → ℝ))
    {z : (ι → ℂ)} (h : z ∈ ball (point y x) r) : ∀ i, r ≤ -(z i).im := by
  rw [mem_ball,dist_eq_norm] at h
  intro i
  have a := (abs_im_le_norm _).trans ((norm_le_pi_norm _ i).trans h.le)
  simp only [Pi.sub_apply,coords,sub_im,mul_I_im,ofReal_im,ofReal_re] at a
  linarith only [u,(le_abs_self _).trans a]

theorem radius (h : DifferentiableOn ℂ W (domain ι)) {r y : ℝ} (p : 0 < r)
    (u : 2*r ≤ y) (x : (ι → ℝ)) {K : ℝ}
    (b : ∀ z ∈ ball (point y x) r, ‖W z‖ ≤ K) :
    ‖tangent dir (slice W) y x‖ ≤ (K+K)/r := by
  have i : ball (point y x) r ⊆ domain ι := by
    intro z hz
    exact fun i => neg_pos.mp (p.trans_le (close u x hz i))
  rw [tangent,(horizontal h (show 0 < y by linarith) x).fderiv]
  change ‖fderiv ℂ W (point y x) (embed dir)‖ ≤ _
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) dir_bound)
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (h.mono i) _ p
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (b z hz) (b _ (mem_ball_self p)))

theorem family (h : DifferentiableOn ℂ W (domain ι)) {B : ℝ} (b : 0 ≤ B) (w : Bound W d B) :
    Family (slice W) dir d := by
  refine ⟨fun y hy x => (horizontal h hy x).differentiableAt,
    fun _ hy => vertical h hy,⟨B*5^d,by positivity,?_⟩,?_⟩
  · intro y p q x
    have a := w (point y x) y p q (fun i => by simp [coords])
    rw [mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left
      (weight_bound d x ((size p x).trans (by linarith))) b)
  intro y p q
  let r := y/4
  have j : 0 < r := by unfold r; positivity
  have k : r ≤ 1 := by unfold r; linarith
  let M := B*5^d/r^d
  refine ⟨(M+M)/r,?_⟩
  filter_upwards [Ioo_mem_nhds (show 2*r < y by unfold r; linarith) (show y < 2 by linarith)]
    with t ht
  intro x
  have a : 0 < t := (by positivity : 0 < 2*r).trans ht.1
  rw [div_mul_eq_mul_div,add_mul]
  apply radius h j ht.1.le
  intro z hz
  have u := close ht.1.le x hz
  have s := mem_ball.mp hz
  rw [dist_eq_norm] at s
  have l : ‖z‖ ≤ ‖x‖+3 := by
    linarith only [norm_le_norm_sub_add z (point t x),s,k,size a x,ht.2]
  unfold M
  rw [div_mul_eq_mul_div,mul_assoc]
  exact (le_div_iff₀ (by positivity)).mpr ((w z r j k u).trans
    (mul_le_mul_of_nonneg_left (weight_bound d x l) b))

theorem boundary (h : DifferentiableOn ℂ W (domain ι)) {B : ℝ} (b : 0 ≤ B)
    (g : Bound W d B) :
    ∃ L : Test ι →L[ℂ] ℂ, ∀ p : Test ι,
      Tendsto (fun y : ℝ => pairing (slice W) p y) (𝓝[>] 0) (𝓝 (L p)) :=
  SchwartzEdge.boundary (family h b g)

/-! For each fixed Schwartz test the bound is linear in the growth
constant B and independent of the common depth. -/

variable {B : ℝ}

def J (W : (ι → ℂ) → ℂ) (p : Test ι) (x : ℝ) := pairing (slice W) p (x^2)

def Estimate (ι : Type) [Fintype ι] (d n : ℕ) : Prop :=
  ∀ p : Test ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : (ι → ℂ) → ℂ) (B : ℝ),
    DifferentiableOn ℂ W (domain ι) → 0 ≤ B → Bound W d B →
    ∀ x : ℝ, 0 < x → x ≤ 1 → ‖J W p x‖ * x^n ≤ C*B

theorem initial (d : ℕ) : Estimate ι d (2*d) := by
  intro p
  let A := ∫ x, ‖p x‖ * weight d x
  have a : 0 ≤ A := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (wp d x)
  refine ⟨A*5^d,by positivity,fun W B h b g t ht qt => ?_⟩
  have y : 0 < t^2 := pow_pos ht _
  have q := pow_le_one₀ ht.le qt (n := 2)
  have v := family h b g
  have l := SchwartzEdge.integrable v p y q
  rw [J,pairing,pow_mul,mul_right_comm A,mul_assoc]
  apply (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_pos y d).le).trans
  unfold A
  rw [← integral_mul_const,← integral_mul_const]
  refine integral_mono (l.norm.mul_const _) ((dominated p d).mul_const _) (fun x => ?_)
  have f (r : ℝ) (i : ι) : r ≤ -(point r x i).im := by simp [coords]
  have z := g (point (t^2) x) (t^2) y q (f _)
  have u := weight_bound d x ((size y x).trans (by linarith))
  simp only [norm_mul,mul_assoc]
  rw [mul_comm (weight _ _) _,mul_assoc B]
  exact mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left u b)) (norm_nonneg _)

theorem equation (h : DifferentiableOn ℂ W (domain ι)) (b : 0 ≤ B) (g : Bound W d B) :
    WeakEdge.Equation (J W) (testDerivative dir) := by
  intro p x hx ex
  have u := (SchwartzEdge.derivative (family h b g) p (x^2)
    (by positivity) (pow_le_one₀ hx.le ex)).scomp (h := fun y => y^2) x
      ((hasDerivAt_id' x).pow 2)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at u
  exact u

theorem reduce {m : ℕ} (a : Estimate ι d (m+2)) : Estimate ι d (m+1) := by
  intro p
  obtain ⟨C,c,u⟩ := a p
  obtain ⟨D,e,w⟩ := a (testDerivative dir p)
  refine ⟨C+2*D,by positivity,fun W B h b g t ht qt => ?_⟩
  have r := u W B h b g 1 zero_lt_one le_rfl
  rw [one_pow,mul_one] at r
  rw [add_mul,mul_assoc (2:ℝ)]
  refine le_trans (WeakEdge.improve ht qt (by positivity : 0 ≤ 2*(D*B))
    (fun x hx => equation h b g p x (ht.trans_le hx.1) hx.2) ?_) (add_le_add r le_rfl)
  intro x hx
  have l := ht.trans_le hx.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_mul,Complex.norm_I,one_mul]
  have j := mul_le_of_le_one_right (norm_nonneg (J W (testDerivative dir p) x)) hx.2
  linarith only [w W B h b g x l hx.2,mul_le_mul_of_nonneg_right j (pow_pos l (m+2)).le]

theorem first {m : ℕ} (a : Estimate ι d m) : Estimate ι d 1 := by
  induction m with
  | zero =>
    intro p
    obtain ⟨C,c,u⟩ := a p
    refine ⟨C,c,fun W B h b g x hx q => ?_⟩
    have j := u W B h b g x hx q
    rw [pow_zero,mul_one] at j
    rw [pow_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) q).trans j
  | succ m ih =>
    cases m with
    | zero => exact a
    | succ n => exact ih (reduce a)

theorem uniform (d : ℕ) (p : Test ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : (ι → ℂ) → ℂ) (B : ℝ),
      DifferentiableOn ℂ W (domain ι) → 0 ≤ B → Bound W d B →
      ∀ y : ℝ, 0 < y → y ≤ 1 → ‖pairing (slice W) p y‖ ≤ C*B := by
  have a := first (initial (ι := ι) d)
  obtain ⟨C,c,u⟩ := a p
  obtain ⟨D,e,w⟩ := a (testDerivative dir p)
  refine ⟨C+2*D,by positivity,fun W B h b g y hy q => ?_⟩
  let K : NNReal := ⟨2*(D*B),by positivity⟩
  have i : LipschitzOnWith K (J W p) (Ioc 0 1) := by
    apply (convex_Ioc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x (hx : x ∈ Ioc (0:ℝ) 1) => (equation h b g p x hx.1 hx.2).hasDerivWithinAt)
    intro x hx
    change ‖(2*x:ℝ) • (Complex.I * J W (testDerivative dir p) x)‖ ≤ 2*(D*B)
    have j := w W B h b g x hx.1 hx.2
    rw [pow_one] at j
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos zero_lt_two hx.1),norm_mul,
      Complex.norm_I,one_mul]
    linarith only [j]
  have s := u W B h b g 1 zero_lt_one le_rfl
  rw [one_pow,mul_one] at s
  have hx : Real.sqrt y ∈ Ioc (0:ℝ) 1 := ⟨Real.sqrt_pos.mpr hy,by
    simpa using Real.sqrt_le_sqrt q⟩
  have k := i.dist_le_mul 1 ⟨zero_lt_one,le_rfl⟩ _ hx
  rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2)] at k
  have z := (norm_le_norm_add_norm_sub _ _).trans (add_le_add s
    (k.trans (mul_le_of_le_one_right K.coe_nonneg (sub_le_self _ hx.1.le))))
  rw [add_mul,mul_assoc (2:ℝ)]
  rw [J,Real.sq_sqrt hy.le] at z
  exact z

end
end Theory.FiniteEdge
