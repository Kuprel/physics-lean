import math.TubeGrowth
import math.SchwartzEdge

/-!
# The simultaneous real boundary of two complex times

The polynomial estimate gives domination of the normal derivative
on every positive-depth slice by the Schwarz estimate on small balls.
Test both times together against one arbitrary Schwartz function.
-/
namespace Theory.TubeEdge
open HeatInsertions TubeGrowth SchwartzEdge Set Complex Metric Filter Topology MeasureTheory
open scoped SchwartzMap
noncomputable section

abbrev Times := ℝ × ℝ
abbrev Pair := ℂ × ℂ
abbrev Test := 𝓢(Times,ℂ)
def embed : Times →L[ℝ] Pair := ofRealCLM.prodMap ofRealCLM
def dir : Times := (1,1)
def normal := (-I) • embed dir
def point (y : ℝ) (x : Times) := embed x + y • normal
def slice (W : Pair → ℂ) (y : ℝ) (x : Times) := W (point y x)

theorem coords (y : ℝ) (x : Times) :
    point y x = (x.1-y*I,x.2-y*I) := by
  ext <;> simp [point,normal,dir,embed,real_smul,sub_eq_add_neg]

theorem mem {y : ℝ} (hy : 0 < y) (x : Times) : point y x ∈ tube := by
  rw [coords]
  change ((x.1:ℂ)-y*I).im < 0 ∧ ((x.2:ℂ)-y*I).im < 0
  simp [hy]

theorem size {y : ℝ} (hy : 0 < y) (x : Times) : ‖point y x‖ ≤ ‖x‖+y := by
  have a : ‖embed x‖ = ‖x‖ := by simp [embed,Prod.norm_def]
  have b : ‖normal‖ = 1 := by simp [normal,embed,dir,Prod.norm_def]
  apply (norm_add_le _ _).trans
  rw [norm_smul,b,a,Real.norm_eq_abs,abs_of_pos hy,mul_one]

variable {W : Pair → ℂ} {d : ℕ}

theorem horizontal (h : DifferentiableOn ℂ W tube) {y : ℝ} (hy : 0 < y) (x : Times) :
    HasFDerivAt (slice W y)
      (((fderiv ℂ W (point y x)).restrictScalars ℝ).comp embed) x := by
  have a := (h.differentiableAt (open_tube.mem_nhds (mem hy x))).hasFDerivAt
  exact (a.restrictScalars ℝ).comp x (embed.hasFDerivAt.add_const (y • normal))

theorem vertical (h : DifferentiableOn ℂ W tube) {y : ℝ} (hy : 0 < y) (x : Times) :
    HasDerivAt (fun t => slice W t x) (-I*tangent dir (slice W) y x) y := by
  have a := (h.differentiableAt (open_tube.mem_nhds (mem hy x))).hasFDerivAt
  have j : HasDerivAt (fun s : ℝ => point s x) normal y := by
    have u := ((hasDerivAt_id' y).smul_const normal).const_add (embed x)
    rw [one_smul] at u
    exact u
  have b := (a.restrictScalars ℝ).comp_hasDerivAt y j
  rw [tangent,(horizontal h hy x).fderiv]
  change HasDerivAt _ (-I*(fderiv ℂ W (point y x) (embed dir))) y
  rw [← smul_eq_mul,← map_smul]
  exact b

theorem weight_bound (d : ℕ) (x : Times) {z : Pair} (b : ‖z‖ ≤ ‖x‖+3) :
    (1+‖z‖)^d ≤ 5^d * weight d x := by
  rcases le_total ‖x‖ 1 with a|a
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖z‖ ≤ 5) d).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖z‖ ≤ 5*‖x‖) d).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem close {r y : ℝ} (u : 2*r ≤ y) (x : Times)
    {z : Pair} (h : z ∈ ball (point y x) r) : r ≤ -z.1.im ∧ r ≤ -z.2.im := by
  rw [mem_ball,dist_eq_norm,coords] at h
  have a := (abs_im_le_norm _).trans ((norm_fst_le _).trans h.le)
  have b := (abs_im_le_norm _).trans ((norm_snd_le _).trans h.le)
  simp only [Prod.fst_sub,Prod.snd_sub,sub_im,mul_I_im,ofReal_im,ofReal_re] at a b
  exact ⟨by linarith only [u,(le_abs_self _).trans a],by
    linarith only [u,(le_abs_self _).trans b]⟩

theorem radius (h : DifferentiableOn ℂ W tube) {r y : ℝ} (p : 0 < r)
    (u : 2*r ≤ y) (x : Times) {K : ℝ}
    (b : ∀ z ∈ ball (point y x) r, ‖W z‖ ≤ K) :
    ‖tangent dir (slice W) y x‖ ≤ (K+K)/r := by
  have i : ball (point y x) r ⊆ tube := by
    intro z hz
    obtain ⟨a,c⟩ := close u x hz
    exact ⟨show z.1.im < 0 by linarith,show z.2.im < 0 by linarith⟩
  rw [tangent,(horizontal h (show 0 < y by linarith) x).fderiv]
  change ‖fderiv ℂ W (point y x) (embed dir)‖ ≤ _
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [show ‖embed dir‖ = 1 by simp [embed,dir,Prod.norm_def],mul_one]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (h.mono i) _ p
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (b z hz) (b _ (mem_ball_self p)))

theorem family (h : DifferentiableOn ℂ W tube) (g : Growth W d) :
    Family (slice W) dir d := by
  obtain ⟨B,b,w⟩ := g
  refine ⟨fun y hy x => (horizontal h hy x).differentiableAt,
    fun _ hy => vertical h hy,⟨B*5^d,by positivity,?_⟩,?_⟩
  · intro y p q x
    have a := w (point y x) y p q (by simp [coords]) (by simp [coords])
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
  obtain ⟨u,v⟩ := close ht.1.le x hz
  have s := mem_ball.mp hz
  rw [dist_eq_norm] at s
  have l : ‖z‖ ≤ ‖x‖+3 := by
    linarith only [norm_le_norm_sub_add z (point t x),s,k,size a x,ht.2]
  unfold M
  rw [div_mul_eq_mul_div,mul_assoc]
  exact (le_div_iff₀ (by positivity)).mpr ((w z r j k u v).trans
    (mul_le_mul_of_nonneg_left (weight_bound d x l) b))

theorem boundary (h : DifferentiableOn ℂ W tube) (g : Growth W d) :
    ∃ L : Test →L[ℂ] ℂ, ∀ p : Test,
      Tendsto (fun y : ℝ => ∫ x : Times, p x * W (x.1-y*I,x.2-y*I))
        (𝓝[>] 0) (𝓝 (L p)) := by
  simpa only [slice,coords] using SchwartzEdge.boundary (family h g)

end
end Theory.TubeEdge
