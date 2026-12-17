import FromAxioms.SchwingerLocus
import FromAxioms.SchwingerMultitime
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Arbitrarily localized unit-mass probes at fixed ordered centers

The connected Euclidean signal stays uniformly away from zero while
the product of the four probes approaches point evaluation. For every
sufficiently small radius the displaced cumulant also has a unique
nonzero joint spacetime boundary. The estimates here do not give a
uniform boundary estimate as the radius tends to zero.
-/
namespace FromAxioms.SchwingerLocal
open Filter Topology MeasureTheory Metric
open BulkDistribution (Plane Test)
open SmearFourth (Weak)
open SchwingerGrowth (Points)
open SchwingerDefect (connected)
open SchwingerWindows (Window)
open SchwingerMultitime (Witness)
open scoped ContDiff
noncomputable section
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

include hs in
theorem bound (f : Fin 4 → Test) (c : ∀ i, HasCompactSupport ⇑(f i))
    (p : ∀ i z, 0 ≤ f i z) :
    |connected ht f| ≤ SchwingerDefect.price t * ∏ i, ∫ z, f i z := by
  let G := SchwingerGrowth.tensor (fun i => ⇑(f i))
  have d : Continuous G :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  have h : HasCompactSupport G := by
    apply HasCompactSupport.intro (isCompact_univ_pi fun i =>
      (show IsCompact (tsupport ⇑(f i)) from c i))
    intro x hx
    by_contra u
    exact hx (fun i _ => subset_tsupport ⇑(f i) (show f i (x i) ≠ 0 from
      fun z => u (Finset.prod_eq_zero (Finset.mem_univ i) z)))
  have m (x) : 0 ≤ G x := Finset.prod_nonneg fun i _ => p i (x i)
  have e : (∫ x, |G x|) = ∏ i, ∫ z, f i z := by
    simp_rw [fun x => abs_of_nonneg (m x)]
    exact integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 4 => Plane) (fun i => ⇑(f i))
  have u := JointMesh.limit d.abs h.abs
  rw [e] at u
  have a := le_of_tendsto_of_tendsto' (SchwingerDefect.on_tensor ht hs f).abs
    (u.const_mul (SchwingerDefect.price t)) (fun n => SchwingerDefect.estimate ht n G)
  rwa [abs_neg] at a

structure Quantitative (x : Points 4) (γ r : ℝ) (b : Window) : Prop where
  widths : ∀ i, b.width i = r+r
  supports : ∀ i, tsupport ⇑(b.f i) ⊆ closedBall (x i) r
  normalized : ∀ i, (∫ z, b.f i z) = 1
  lower : γ < -connected ht b.f
  upper : -connected ht b.f ≤ SchwingerDefect.price t
  witness : Witness ht b

include hs in
theorem narrow {x : Points 4} (m : StrictMono (fun i => (x i).1))
    {γ : ℝ} (vγ : 0 < γ) (u : SchwingerRefine.Strong ht γ x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ b : Window, Quantitative ht x γ r b := by
  have sep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j : Fin 4, i < j → (x i).1 + r < (x j).1 - r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have p : (x i).1 < (x j).1 := m h
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (half_pos (sub_pos.mpr p)))] with r hr _
      linarith only [hr]
    exact Eventually.of_forall fun _ q => (h q).elim
  filter_upwards [sep,self_mem_nhdsWithin] with r v hr
  obtain ⟨f,p,w,e,l⟩ := u r hr
  have k (i) : tsupport ⇑(f i) ⊆ closedBall (x i) r :=
    closure_minimal (fun z h => mem_closedBall.mpr (e i z h).le) isClosed_closedBall
  have c (i) : HasCompactSupport ⇑(f i) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (k i)
  let b : Window := {
    f := f
    start := fun i => (x i).1 - r
    width := fun _ => r+r
    pos := fun _ => add_pos hr hr
    located := by
      intro i z h
      have j := mem_closedBall.mp (k i (subset_tsupport _ h))
      rw [Prod.dist_eq,Real.dist_eq,max_le_iff] at j
      obtain ⟨l,a⟩ := abs_le.mp j.1
      constructor <;> linarith
    order := by
      intro i j h
      linarith only [v i j h] }
  have n : connected ht b.f < 0 := neg_pos.mp (vγ.trans l)
  obtain ⟨g,d⟩ := SchwingerWindows.edges b ht n
  have q := SchwingerMultitime.represents ht b
  refine ⟨b,⟨fun i => rfl,k,w,l,?_,⟨c,p,n,g,d,
    ⟨_,q,fun _ j => SchwingerMultitime.unique ht b j q⟩,?_⟩⟩⟩
  · have z := bound ht hs f c p
    rw [Finset.prod_eq_one (fun i _ => w i),mul_one] at z
    exact (neg_le_abs _).trans z
  · intro L h
    rw [SchwingerMultitime.unique ht b h q]
    exact SchwingerMultitime.region ht b n

def Localized :=
  ∃ x : Points 4, StrictMono (fun i => (x i).1) ∧ SchwingerLocus.Signal ht x ∧
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ b : Window, Quantitative ht x γ r b

include hs in
theorem localized : Localized ht := by
  obtain ⟨x,h,s,γ,v,u⟩ := SchwingerLocus.centers ht hs
  exact ⟨x,h,s,γ,v,narrow ht hs h v u⟩

def kernel (b : Window) (y : Points 4) : ℝ := ∏ i, b.f i (y i)

theorem unit {x : Points 4} {γ r : ℝ} {b : Window} (h : Quantitative ht x γ r b) :
    (∫ y, kernel b y) = 1 := by
  unfold kernel
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 4 => Plane) (fun i => ⇑(b.f i))]
  exact Finset.prod_eq_one fun i _ => h.normalized i

theorem near {x : Points 4} {γ r : ℝ} {b : Window} (h : Quantitative ht x γ r b)
    {y : Points 4} (e : kernel b y ≠ 0) : dist y x ≤ r := by
  refine dist_pi_le_iff'.mpr fun i => mem_closedBall.mp (h.supports i (subset_tsupport _ ?_))
  exact fun v => e (Finset.prod_eq_zero (Finset.mem_univ i) v)

/-- With any such choice of probes the product measures converge to
evaluation at the fixed configuration on all continuous real tests. -/
theorem concentration {x : Points 4} {γ : ℝ} {b : ℝ → Window}
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, Quantitative ht x γ r (b r))
    {F : Points 4 → ℝ} (c : Continuous F) :
    Tendsto (fun r => ∫ y, kernel (b r) y * F y) (𝓝[>] 0) (𝓝 (F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨δ,d,v⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := x)) (ε/2) (half_pos p)
  filter_upwards [h,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds d)] with r hr w
  let G := kernel (b r)
  have k : HasCompactSupport G := HasCompactSupport.intro (isCompact_closedBall x r)
    (fun y q => by_contra fun e => q (mem_closedBall.mpr (near ht hr e)))
  have a : Continuous G :=
    continuous_finsetProd _ fun i _ => ((b r).f i).continuous.comp (continuous_apply i)
  have j : Integrable G := a.integrable_of_hasCompactSupport k
  have z : (∫ y, G y) = 1 := unit ht hr
  have s : (∫ y, G y * F y) - F x = ∫ y, G y * (F y - F x) := by
    simp_rw [mul_sub]
    have t : Integrable (fun y => G y * F y) :=
      (a.mul c).integrable_of_hasCompactSupport k.mul_right
    rw [integral_sub t (j.mul_const (F x)),integral_mul_const,z,one_mul]
  have i : Integrable (fun y => G y * (F y - F x)) :=
    (a.mul (c.sub continuous_const)).integrable_of_hasCompactSupport k.mul_right
  have m : ∀ y, ‖G y * (F y - F x)‖ ≤ G y * (ε/2) := by
    intro y
    by_cases e : G y = 0
    · simp [e]
    have l : 0 ≤ G y := Finset.prod_nonneg fun i _ => hr.witness.positive i (y i)
    rw [norm_mul,Real.norm_of_nonneg l]
    have t := v ((near ht hr e).trans_lt w)
    rw [dist_eq_norm] at t
    exact mul_le_mul_of_nonneg_left t.le l
  rw [dist_eq_norm,s]
  refine (norm_integral_le_integral_norm _).trans_lt
    ((integral_mono i.norm (j.mul_const _) m).trans_lt ?_)
  rw [integral_mul_const,z,one_mul]
  exact half_lt_self p

def Probes :=
  ∃ x : Points 4, StrictMono (fun i => (x i).1) ∧ SchwingerLocus.Signal ht x ∧
    ∃ γ : ℝ, 0 < γ ∧ ∃ b : ℝ → Window,
      (∀ᶠ r : ℝ in 𝓝[>] 0, Quantitative ht x γ r (b r)) ∧
      ∀ F : Points 4 → ℝ, Continuous F →
        Tendsto (fun r => ∫ y, kernel (b r) y * F y) (𝓝[>] 0) (𝓝 (F x))

include hs in
theorem probes : Probes ht := by
  classical
  obtain ⟨x,h,s,γ,v,q⟩ := localized ht hs
  obtain ⟨_,w,_⟩ := q.exists
  let b (r : ℝ) : Window :=
    if e : ∃ a, Quantitative ht x γ r a then e.choose else w
  have g : ∀ᶠ r : ℝ in 𝓝[>] 0, Quantitative ht x γ r (b r) := by
    filter_upwards [q] with r hr
    unfold b
    rw [dif_pos hr]
    exact hr.choose_spec
  exact ⟨x,h,s,γ,v,b,g,fun _ c => concentration ht g c⟩

/-- The same weak interval gives massive translation dynamics and a
family of localized Euclidean witnesses. Each member at sufficiently
small radius has a nonzero joint boundary in the seven displacement
variables. No limit of these real-time distributions is assumed. -/
theorem construction : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ h : Weak t,
    ∃ hs : 2*t ≤ UniformClustering.radius,
      SchwingerAxioms.Euclidean h (SchwingerFunctions.distribution h hs) ∧
      SchwingerReconstruction.Dynamics h hs ∧
      (∃ q : SchwingerBoxes.Split, SchwingerSignal.Signal h hs q ∧ SchwingerEdge.Detected h hs q) ∧
      Probes h := by
  obtain ⟨ε,p,h⟩ := SchwingerMultitime.construction
  refine ⟨ε,p,fun t q => ?_⟩
  obtain ⟨ht,hs,e,d,r,_⟩ := h t q
  exact ⟨ht,hs,e,d,r,probes ht hs⟩

open SchwingerMultitime (displaced setup shifted)
open SchwingerMoving (Space)
open SchwingerProfiles (Gaps)

theorem offset (b : Window) (x : Space) (s : Gaps) (i : Fin 4) :
    ∃ d : Plane, ∀ z, displaced b x s i z = b.f i (z-d) := by
  have e : ∃ r : ℝ, SchwingerWindows.move b.f s i = ThreePackets.shift r (b.f i) := by
    fin_cases i
    · refine ⟨0,?_⟩
      ext z
      exact congrArg (b.f 0) (sub_zero z).symm
    · exact ⟨s 0,rfl⟩
    · exact ⟨s 0+s 1,rfl⟩
    · exact ⟨s 0+s 1+s 2,rfl⟩
  obtain ⟨r,q⟩ := e
  refine ⟨(0,x i)+(r,0),fun z => ?_⟩
  rw [displaced,q,← sub_sub]
  rfl

include hs in
theorem uniform {z : Points 4} {γ r : ℝ} {b : Window} (h : Quantitative ht z γ r b)
    (x : Space) (s : Gaps) :
    -connected ht (displaced b x s) ∈ Set.Icc 0 (SchwingerDefect.price t) := by
  choose d e using offset b x s
  have c (i) : HasCompactSupport ⇑(displaced b x s i) := by
    rw [funext (e i)]
    exact (h.witness.compact i).comp_homeomorph (Homeomorph.subRight (d i))
  have p (i) (y) : 0 ≤ displaced b x s i y := by rw [e]; exact h.witness.positive _ _
  have m (i) : (∫ y, displaced b x s i y) = 1 := by
    simp_rw [e i]
    rw [integral_sub_right_eq_self]
    exact h.normalized _
  have u := bound ht hs _ c p
  rw [Finset.prod_eq_one (fun i _ => m i),mul_one] at u
  refine ⟨?_,(neg_le_abs _).trans u⟩
  apply ge_of_tendsto' (SchwingerDefect.on_tensor ht hs (displaced b x s))
  intro n
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => p i _)))
    (SchwingerDefect.bound ht _ _ _ _).1

include hs in
/-- The bound is independent of width, spatial position and positive
Euclidean displacement. Only the imaginary time axes are used here. -/
theorem axis_bound {z : Points 4} {γ r : ℝ} {b : Window} (h : Quantitative ht z γ r b)
    (x : Space) (s : Gaps) (p : ∀ i, 0 < s i) :
    ‖SchwingerParameters.tube ht (setup b) (shifted b x) (FiniteTube.axis s)‖ ≤
      SchwingerDefect.price t := by
  obtain ⟨l,u⟩ := uniform ht hs h x s
  rw [SchwingerMultitime.euclidean ht b x s p,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (neg_nonneg.mp l)]
  exact u

end
end FromAxioms.SchwingerLocal
