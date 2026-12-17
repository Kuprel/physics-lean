import FromAxioms.PatchLimit
import FromAxioms.RegionProducts
import FromAxioms.ConnectedSpace

/-!
# Controlling unbounded products in the interacting state

Square moments bound the error of clipping a product of signed fields.
The bound is simultaneous over all interaction profiles.
-/
namespace FromAxioms.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff Φ samplePart)
open BulkState (algebra state)
open RegionProducts (Bdd expect)
open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)
open SmearFourth (Weak)
open scoped BoundedContinuousFunction
noncomputable section
variable {t : ℝ} (ht : Weak t)

def Controlled (X : algebra ht) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {w : Site n → ℝ} (hw : Region w),
    expect ht hw (X^2) ≤ C

theorem sub {X Y : algebra ht} (a : Controlled ht X) (b : Controlled ht Y) :
    Controlled ht (X-Y) := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨D,d,g⟩ := b
  refine ⟨2*(C+D),by positivity,?_⟩
  intro n w hw
  have p := RegionProducts.positive ht hw (X+Y)
  have e : (X-Y)^2 + (X+Y)^2 = X^2 + X^2 + (Y^2 + Y^2) := by ring
  have r := congrArg (expect ht hw) e
  simp only [map_add] at r
  linarith only [r,p,h hw,g hw]

theorem products {I : Type} (s : Finset I) (f : I → Test) :
    Controlled ht (∏ i ∈ s, Φ ht (f i)) := by
  classical
  suffices ∀ u : algebra ht, Bdd ht u → Controlled ht (u * (∏ i ∈ s, Φ ht (f i))) by
    simpa only [one_mul] using this 1 (RegionProducts.bdd_one ht)
  induction s using Finset.induction_on with
  | empty =>
    intro u b
    rw [prod_empty,mul_one]
    simpa only [Controlled,pow_one] using b 1
  | @insert i s h ih =>
    intro u b
    rw [prod_insert h,← mul_assoc]
    change Controlled ht (u*(BulkState.field ht (samplePart (f i)) -
      BulkState.field ht (samplePart (-(f i)))) * _)
    rw [mul_sub,sub_mul]
    exact sub ht (ih _ (Bdd.mul ht b (RegionProducts.bdd_field ht _)))
      (ih _ (Bdd.mul ht b (RegionProducts.bdd_field ht _)))

def clip (K x : ℝ) := max (-K) (min K x)

theorem bounded {K : ℝ} (p : 0 < K) (x : ℝ) : |clip K x| ≤ K :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem error {K : ℝ} (p : 0 < K) (x : ℝ) : K * |x - clip K x| ≤ x^2 := by
  unfold clip
  rcases le_total x (-K) with a|a
  · rw [min_eq_right (by linarith : x ≤ K),max_eq_left a,abs_of_nonpos (sub_nonpos.mpr a)]
    nlinarith [sq_nonneg (x+K)]
  rcases le_total x K with b|b
  · rw [min_eq_right b,max_eq_right a,sub_self,abs_zero,mul_zero]
    exact sq_nonneg _
  rw [min_eq_left b,max_eq_right (by linarith : -K ≤ K),abs_of_nonneg (sub_nonneg.mpr b)]
  nlinarith [sq_nonneg (x-K)]

variable {I : Type} [Fintype I]

def probe {K : ℝ} (p : 0 < K) (s : Finset I) : Vec I →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => clip K (∏ i ∈ s, x i),by unfold clip; fun_prop⟩
    (K + K) (by
      intro x y
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (bounded p _) (bounded p _)))

omit [Fintype I] in
theorem read (s : Finset I) (f : I → Test) (n : ℕ) (x : Space n) :
    (∏ i ∈ s, Φ ht (f i)).val n x = ∏ i ∈ s, values f n x i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; rfl
  | @insert i s h ih =>
    rw [prod_insert h,prod_insert h]
    change (BulkDistribution.smear ht (f i)).val n x * (∏ i ∈ s, Φ ht (f i)).val n x = _
    rw [BulkDistribution.read,ih,SmearedQuartic.value,FreeKernel.eval]

end
end FromAxioms.BulkRotation

namespace FromAxioms.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff Φ samplePart)
open BulkState (algebra state)
open RegionProducts (Bdd expect)
open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)
open SmearFourth (Weak)
open scoped BoundedContinuousFunction
noncomputable section
variable {t : ℝ} (ht : Weak t)

open StableTilt (mean raw Observable Stable)
variable {K : ℝ}

theorem trim {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ] {V X : D → ℝ} (h : Stable μ V)
    (p : 0 ≤ t) (a : Observable μ X) (k : 0 < K) :
    K * |mean μ V X t - mean μ V (fun x => clip K (X x)) t| ≤
      mean μ V (fun x => X x^2) t := by
  have q := h.partition p
  have r := h.weighted a p
  have s := h.weighted (a.pow 2) p
  have e : Continuous (fun x => clip K (X x)) := by
    have := a.cont
    unfold clip
    fun_prop
  have d : ∀ᵐ x ∂μ, ‖clip K (X x)‖ ≤ K := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact bounded k _
  have g := (CappedWeight.integrable h p).bdd_mul e.aestronglyMeasurable d
  rw [mean,mean,mean,← sub_div,abs_div,abs_of_pos q,← mul_div_assoc,div_le_div_iff_of_pos_right q]
  unfold raw
  rw [← integral_sub r g]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs k.le).trans ?_
  rw [← integral_const_mul]
  refine integral_mono ((r.sub' g).abs.const_mul _) s ?_
  intro x
  simp only [← sub_mul,abs_mul,abs_of_pos (exp_pos _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (error k _) (exp_pos _).le

theorem compare {I : Type} [Fintype I] (s : Finset I) (f : I → Test) (k : 0 < K)
    {φ : Test} {n : ℕ} (hw : Region (coeff φ : Site n → ℝ)) :
    K * dist (expect ht hw (∏ i ∈ s, Φ ht (f i)))
      (PatchLimit.mean 1 t φ f (probe k s) n) ≤
        expect ht hw ((∏ i ∈ s, Φ ht (f i))^2) := by
  rw [Real.dist_eq]
  have q := trim (ShellEstimates.stable hw.pos) ht.1.le
    (BulkState.obs ht (∏ i ∈ s, Φ ht (f i)) n) k
  have e : (fun x => clip K ((∏ i ∈ s, Φ ht (f i)).val n x)) =
      fun x => probe k s (values f n x) := by
    ext1 x
    rw [read]
    rfl
  rw [e] at q
  exact q

end
end FromAxioms.BulkRotation

namespace FromAxioms.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff Φ samplePart)
open BulkState (algebra state)
open RegionProducts (Bdd expect)
open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)
open SmearFourth (Weak)
open scoped BoundedContinuousFunction
noncomputable section
variable {t : ℝ} (ht : Weak t)

open RegionProducts (every whole)
open GreenLimit (E)
open FreeKernel (plane)
open scoped ContDiff

def full {I : Type} (s : Finset I) (f : I → Test) (n : ℕ) :=
  expect ht (every n) (∏ i ∈ s, Φ ht (f i))

theorem request {I : Type} [Fintype I] (hs : 2*t ≤ UniformClustering.radius)
    (s : Finset I) (f : I → Test) {ε : ℝ} (p : 0 < ε) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ {K : ℝ} (k : 0 < K), D ≤ K →
      ∀ {φ : Test} {n : ℕ}, Region (coeff φ : Site n → ℝ) →
        (∀ i : Site n, radius i ≤ r → φ (point i) = 1) →
        dist (full ht s f n) (PatchLimit.mean 1 t φ f (probe k s) n) < ε := by
  obtain ⟨r,b,g⟩ := RegionProducts.finite ht hs s f _ (half_pos p)
  obtain ⟨C,c,h⟩ := products ht s f
  have q := half_pos p
  refine ⟨r,(C+1)/(ε/2),b,by positivity,?_⟩
  intro K k d φ n hw v
  have e : dist (full ht s f n) (expect ht hw (∏ i ∈ s, Φ ht (f i))) < ε/2 := by
    rw [Real.dist_eq]
    exact g (every n) hw (fun i u => by rw [whole,coeff,v i u,mul_one])
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le e ?_).trans_eq (add_halves ε))
  apply le_of_mul_le_mul_left _ k
  exact ((compare ht s f k hw).trans (h hw)).trans
    ((lt_add_one C).le.trans ((div_le_iff₀ q).mp d))

theorem window {r : ℝ} (h : 0 < r) :
    ∃ φ : Test, HasCompactSupport (fun x => φ x) ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      ∀ (R : Rotation) {n : ℕ} (i : Site n), radius i ≤ r → pull R φ (point i) = 1 := by
  let b : ContDiffBump (0 : E) := ⟨r,r+1,h,lt_add_one _⟩
  have c := b.hasCompactSupport.comp_homeomorph plane.symm.toHomeomorph
  let φ : Test := c.toSchwartzMap (b.contDiff.comp plane.symm.contDiff)
  refine ⟨φ,c,fun _ => b.nonneg,fun _ => b.le_one,?_⟩
  intro R n i v
  change b (plane.symm (plane (R (plane.symm (point i))))) = 1
  rw [plane.symm_apply_apply]
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,R.norm_map]
  refine le_trans ?_ v
  rw [WindowGeometry.radial]
  apply le_of_sq_le_sq _ (by positivity)
  change ‖WithLp.toLp 2 (point i)‖^2 ≤ _
  rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,Real.norm_eq_abs]
  change |coord i.1| ^ 2 + |coord i.2| ^ 2 ≤ _
  nlinarith [mul_nonneg (abs_nonneg (coord i.1)) (abs_nonneg (coord i.2))]

end
end FromAxioms.BulkRotation

namespace FromAxioms.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff Φ samplePart)
open BulkState (algebra state)
open RegionProducts (Bdd expect)
open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)
open SmearFourth (Weak)
open scoped BoundedContinuousFunction
noncomputable section
variable {t : ℝ} (ht : Weak t)

open PatchLimit (identity)
open RegionProducts (every whole)

theorem simultaneous (hs : 2*t ≤ UniformClustering.radius) {I : Type} [Fintype I]
    (s : Finset I) (f : I → Test) :
    ∃ l : ℝ, ∀ R, Tendsto (full ht s (fun i => pull R (f i))) atTop (𝓝 l) := by
  refine PatchLimit.shared identity _ ?_
  intro R S ε p
  let v (T : Rotation) := fun i => pull T (f i)
  obtain ⟨r,A,a,c,u⟩ := request ht hs s (v R) (half_pos p)
  obtain ⟨s',B,b,d,w⟩ := request ht hs s (v S) (half_pos p)
  have k : 0 < max A B := c.trans_le (le_max_left _ _)
  obtain ⟨φ,q,h,g,y⟩ := window (a.trans_le (le_max_left r s'))
  obtain ⟨l,z⟩ := PatchLimit.local_limit (m := 1) le_rfl ht.1.le hs q h g f (probe k s)
  have hw (T : Rotation) (n : ℕ) : Region (coeff (pull T φ) : Site n → ℝ) :=
    let e := PatchLimit.local_weight h g T n
    ⟨e.nonneg,e.cell⟩
  refine ⟨l,?_,?_⟩
  · filter_upwards [Metric.tendsto_nhds.mp (z R) _ (half_pos p)] with n hn
    have e := u k (le_max_left _ _) (hw R n) (fun i e => y R i (e.trans (le_max_left _ _)))
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add e hn).trans_eq (add_halves ε))
  filter_upwards [Metric.tendsto_nhds.mp (z S) _ (half_pos p)] with n hn
  have e := w k (le_max_right _ _) (hw S n) (fun i e => y S i (e.trans (le_max_right _ _)))
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add e hn).trans_eq (add_halves ε))

variable {I : Type}

theorem canonical (s : Finset I) (f : I → Test) :
    Tendsto (full ht s f) (SchwingerLimit.along QuarticTori.sizes)
      (𝓝 (state ht (∏ i ∈ s, Φ ht (f i)))) :=
  BulkState.tendsto ht (∏ i ∈ s, Φ ht (f i))

theorem limit (hs : 2*t ≤ UniformClustering.radius) (s : Finset I) (f : I → Test)
    (R : Rotation) :
    Tendsto (full ht s (fun i => pull R (f i))) atTop
      (𝓝 (state ht (∏ i ∈ s, Φ ht (f i)))) := by
  classical
  obtain ⟨l,u⟩ := simultaneous ht hs (univ : Finset ↥s) (fun i => f i)
  have h (S : Rotation) : Tendsto (full ht s (fun i => pull S (f i))) atTop (𝓝 l) := by
    have e := u S
    unfold full at e ⊢
    simpa only [← prod_subtype s (fun _ => Iff.rfl) (fun i => Φ ht (pull S (f i)))] using e
  have p : SchwingerLimit.along QuarticTori.sizes ≤ atTop :=
    (SchwingerLimit.refines _).trans QuarticTori.large
  have a : Tendsto (full ht s f) atTop (𝓝 l) := h identity
  rw [← tendsto_nhds_unique (a.mono_left p) (canonical ht s f)]
  exact h R

theorem invariant (hs : 2*t ≤ UniformClustering.radius) (s : Finset I) (f : I → Test)
    (R : Rotation) :
    state ht (∏ i ∈ s, Φ ht (pull R (f i))) = state ht (∏ i ∈ s, Φ ht (f i)) :=
  tendsto_nhds_unique (canonical ht s _) ((limit ht hs s f R).mono_left
    ((SchwingerLimit.refines _).trans QuarticTori.large))

end
end FromAxioms.BulkRotation

namespace FromAxioms.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff Φ samplePart)
open BulkState (algebra state)
open RegionProducts (Bdd expect)
open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)
open SmearFourth (Weak)
open scoped BoundedContinuousFunction
noncomputable section
variable {t : ℝ} (ht : Weak t)

open RegionProducts (every moment)

def Exhaust (w : ∀ n, Site n → ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ i, radius i ≤ r → w n i = spacing n^2

theorem everywhere : Exhaust RegionProducts.whole :=
  fun _ _ => Eventually.of_forall fun _ _ _ => rfl

variable {I : Type}

/-- The common limit holds for every region profile between zero and
full strength that eventually fills each fixed physical window. -/
theorem growing (hs : 2*t ≤ UniformClustering.radius) {w : ∀ n, Site n → ℝ}
    (hw : ∀ n, Region (w n)) (g : Exhaust w) (s : Finset I) (f : I → Test) (R : Rotation) :
    Tendsto (fun n => moment (hw n) t s (fun i => pull R (f i))) atTop
      (𝓝 (state ht (∏ i ∈ s, Φ ht (f i)))) := by
  let v i := pull R (f i)
  refine tendsto_of_tendsto_of_dist (limit ht hs s f R) ?_
  refine Metric.tendsto_nhds.mpr ?_
  intro ε p
  obtain ⟨r,u,b⟩ := RegionProducts.finite ht hs s v ε p
  filter_upwards [g r u] with n a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Real.dist_eq,← RegionProducts.apply ht]
  exact b (every n) (hw n) (fun i h => (a i h).symm)

theorem euclidean (hs : 2*t ≤ UniformClustering.radius) (s : Finset I) (f : I → Test)
    (R : Rotation) (a : Plane) :
    state ht (∏ i ∈ s, Φ ht (BulkTransport.translate a (pull R (f i)))) =
      state ht (∏ i ∈ s, Φ ht (f i)) :=
  (BulkTransport.invariant ht s (fun i => pull R (f i)) a).trans (invariant ht hs s f R)

end
end FromAxioms.BulkRotation

namespace FromAxioms.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff Φ samplePart)
open BulkState (algebra state)
open RegionProducts (Bdd expect)
open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)
open SmearFourth (Weak)
open scoped BoundedContinuousFunction
noncomputable section
variable {t : ℝ} (ht : Weak t)

open ScalarHamiltonian (H vacuum realTime)
open ChainFields (sources)
open SmoothExcitation (source)
open _root_.FromAxioms.ConnectedSpace (displaced)
open RegionProducts (moment)

/-- One weak-coupling interval and one state for the full-sequence
Euclidean limits, the gap and a nonzero connected packet distribution.
This does not yet construct a local Lorentz-covariant Minkowski field. -/
theorem construction : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
    let A := ScalarTransfer.build ht
    (∀ (w : ∀ n, Site n → ℝ) (hw : ∀ n, Region (w n)), Exhaust w →
      ∀ (I : Type) (s : Finset I) (f : I → Test) (R : Rotation),
        Tendsto (fun n => moment (hw n) t s (fun i => pull R (f i))) atTop
          (𝓝 (state ht (∏ i ∈ s, Φ ht (f i))))) ∧
    (∀ (I : Type) (s : Finset I) (f : I → Test) (R : Rotation) (a : Plane),
      state ht (∏ i ∈ s, Φ ht (BulkTransport.translate a (pull R (f i)))) =
        state ht (∏ i ∈ s, Φ ht (f i))) ∧
    state ht (Φ ht BulkDistribution.probe ^ 4) -
      3*(state ht (Φ ht BulkDistribution.probe ^ 2))^2 < 0 ∧
    IsSelfAdjoint (H A) ∧ Stone.generator (realTime A) = H A ∧
    (∀ x, (x,0) ∈ (H A).graph → ∃ c : ℂ, x = c • vacuum A) ∧
    (∀ r ∈ Set.Ioo (0:ℝ) (1/16), (r:ℂ) ∉ EuclideanGap.spectrum (H A)) ∧
    ∃ (d : ℝ) (hd : 0 < d) (f : sources d), f.val = source ∧
      ∃ L : ConnectedSpace.Test →L[ℂ] ℂ, L ≠ 0 ∧ ∀ p : ConnectedSpace.Test,
        Integrable (fun x => displaced ht hd f x (SchwartzSlice.slice x p)) ∧
        L p = ∫ x, displaced ht hd f x (SchwartzSlice.slice x p) := by
  obtain ⟨ε,p,h⟩ := ConnectedSpace.construction
  refine ⟨min ε (UniformClustering.radius / 2),lt_min p (half_pos UniformClustering.radius_pos),
    fun t q => ?_⟩
  obtain ⟨ht,z⟩ := h t ⟨q.1,q.2.trans (min_le_left _ _)⟩
  have hs : 2*t ≤ UniformClustering.radius := by
    linarith only [q.2.trans (min_le_right _ _)]
  exact ⟨ht,fun _ hw g _ => growing ht hs hw g,fun _ => euclidean ht hs,
    BulkDistribution.nonGaussian ht,z⟩

end
end FromAxioms.BulkRotation
