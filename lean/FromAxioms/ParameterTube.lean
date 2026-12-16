import FromAxioms.FiniteIdentity
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Continuous field parameters in the complex time domain

A continuous real-linear dependence of the Euclidean moments on a
test function persists under continuation. To reach any point in the
lower half-plane, take a Taylor disk centered sufficiently far down
the negative imaginary axis. Difference quotients on that axis and
Taylor partial sums preserve continuity by Banach-Steinhaus.
-/
namespace FromAxioms.ParameterTube
open HeatWords (domain)
open HeatBoundary (lower)
open PacketUniqueness (axis below)
open Complex Filter Set Metric
open scoped Topology
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℝ E] [BarrelledSpace ℝ E]

def Linear (f : E → ℂ) : Prop := ∃ L : E →L[ℝ] ℂ, ∀ x, L x = f x

variable {f g : E → ℂ}

omit [IsUniformAddGroup E] [ContinuousSMul ℝ E] [BarrelledSpace ℝ E] in
theorem Linear.continuous (u : Linear f) : Continuous f := by
  obtain ⟨L,e⟩ := u
  rw [← funext e]
  exact L.continuous

omit [BarrelledSpace ℝ E] [ContinuousSMul ℝ E] [IsUniformAddGroup E] in
theorem Linear.sub (u : Linear f) (v : Linear g) : Linear (fun x => f x - g x) := by
  obtain ⟨L,e⟩ := u
  obtain ⟨R,a⟩ := v
  exact ⟨L-R,fun x => by simp [e,a]⟩

omit [BarrelledSpace ℝ E] [ContinuousSMul ℝ E] [IsUniformAddGroup E] in
theorem Linear.smul (c : ℂ) (u : Linear f) : Linear (fun x => c • f x) := by
  obtain ⟨L,e⟩ := u
  exact ⟨c • L,fun x => by simp [e]⟩

omit [BarrelledSpace ℝ E] [ContinuousSMul ℝ E] [IsUniformAddGroup E] in
theorem sum {α : Type} (s : Finset α) (F : α → E → ℂ) (h : ∀ i, Linear (F i)) :
    Linear (fun x => ∑ i ∈ s, F i x) := by
  choose L e using h
  exact ⟨∑ i ∈ s, L i,fun x => by simp [e]⟩

theorem limit {α : Type} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]
    {F : α → E → ℂ} (h : ∀ i, Linear (F i))
    (t : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) : Linear f := by
  choose L e using h
  have a : Tendsto (fun i x => L i x) l (𝓝 f) :=
    tendsto_pi_nhds.mpr fun x => (t x).congr fun i => (e i x).symm
  exact ⟨continuousLinearMapOfTendsto L a,fun x => rfl⟩

theorem disk {z : ℂ} (h : z ∈ lower) :
    ∃ R : ℝ, 0 < R ∧ z ∈ ball (axis R) R ∧ ball (axis R) R ⊆ lower := by
  have p : 0 < -z.im := neg_pos.mpr h
  let R := (‖z‖^2+1)/(-z.im)
  have q : 0 < R := by unfold R; positivity
  have e : R*(-z.im) = ‖z‖^2+1 := div_mul_cancel₀ _ p.ne'
  refine ⟨R,q,?_,fun w hw => ?_⟩
  · rw [mem_ball,dist_eq_norm]
    have a : ‖z-axis R‖^2 < R^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply] at e ⊢
      simp [axis]
      nlinarith
    nlinarith
  rw [mem_ball,dist_eq_norm] at hw
  have a := (le_abs_self _).trans_lt ((abs_im_le_norm _).trans_lt hw)
  simp [axis] at a
  change w.im < 0
  linarith

theorem axis_limit : Tendsto axis (𝓝[>] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have c : Continuous axis := by unfold axis; fun_prop
  refine ⟨?_,?_⟩
  · simpa [axis] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : 0 < t := ht
  simp [axis,p.ne']

variable {F : E → ℂ → ℂ}

theorem derivative (a : ∀ x, DifferentiableOn ℂ (F x) lower)
    (b : ∀ s : ℝ, 0 < s → Linear (fun x => F x (axis s)))
    (k : ℕ) (r : ℝ) (p : 0 < r) : Linear (fun x => iteratedDeriv k (F x) (axis r)) := by
  have u : IsOpen lower := isOpen_lt continuous_im continuous_const
  induction k generalizing r with
  | zero => simpa only [iteratedDeriv_zero] using b r p
  | succ k ih =>
    have d (x : E) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n (F x)) lower := by
      induction n with
      | zero => simpa only [iteratedDeriv_zero] using a x
      | succ n j => rw [iteratedDeriv_succ]; exact j.deriv u
    let T := fun (s : ℝ) (x : E) => (axis s)⁻¹ •
      (iteratedDeriv k (F x) (axis (r+max 0 s)) - iteratedDeriv k (F x) (axis r))
    refine limit (l := 𝓝[>] (0:ℝ)) (F := T) (fun s =>
      Linear.smul _ ((ih _ (add_pos_of_pos_of_nonneg p (le_max_left _ s))).sub (ih r p))) ?_
    intro x
    rw [iteratedDeriv_succ]
    have q := ((d x k).differentiableAt (u.mem_nhds (below p))).hasDerivAt
    refine (q.tendsto_slope_zero.comp axis_limit).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply,T,max_eq_right (show 0 < t from ht).le]
    rw [show axis (r+t) = axis r + axis t by simp [axis]; ring]

theorem extend (a : ∀ x, DifferentiableOn ℂ (F x) lower)
    (b : ∀ s : ℝ, 0 < s → Linear (fun x => F x (axis s))) {z : ℂ} (h : z ∈ lower) :
    Linear (fun x => F x z) := by
  obtain ⟨r,p,q,u⟩ := disk h
  let D (n : ℕ) (x : E) := (n.factorial:ℂ)⁻¹ • (z-axis r)^n • iteratedDeriv n (F x) (axis r)
  refine limit (l := atTop) (F := fun m x => ∑ i ∈ Finset.range m, D i x)
    (fun m => sum _ D (fun n => Linear.smul _ (Linear.smul _ (derivative a b n r p)))) ?_
  exact fun x => (hasSum_taylorSeries_on_ball ((a x).mono u) q).tendsto_sum_nat

theorem joint {ι : Type} [Fintype ι] {W : E → (ι → ℂ) → ℂ}
    (a : ∀ x, DifferentiableOn ℂ (W x) (domain ι))
    (b : ∀ s : ι → ℝ, (∀ i, 0 < s i) → Linear (fun x => W x (FiniteTube.axis s)))
    {z : ι → ℂ} (hz : z ∈ domain ι) : Linear (fun x => W x z) := by
  classical
  have step (S : Finset ι) (z : ι → ℂ) (p : z ∈ domain ι)
      (q : ∀ i, i ∉ S → ∃ s : ℝ, 0 < s ∧ z i = PacketUniqueness.axis s) :
      Linear (fun x => W x z) := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      choose s hs e using fun i => q i (Finset.notMem_empty i)
      rw [show z = FiniteTube.axis s from funext e]
      exact b s hs
    | @insert i S hi ih =>
      let path := fun w : ℂ => fun j : ι => if j = i then w else z j
      have d : Differentiable ℂ path := by
        apply differentiable_pi.mpr
        intro j
        by_cases k : j = i <;> simp [path,k]
      have m : MapsTo path lower (domain ι) := by
        intro w hw j
        unfold path
        split
        · exact hw
        · exact p j
      have l : Linear (fun x => W x (path (z i))) := by
        refine extend (F := fun x => W x ∘ path) (fun x => (a x).comp d.differentiableOn m)
          (fun s hs => ih _ (m (PacketUniqueness.below hs)) ?_) (p i)
        intro j hj
        by_cases k : j = i
        · exact ⟨s,hs,by simp [path,k]⟩
        simpa only [path,if_neg k] using q j (by simp [k,hj])
      have e : path (z i) = z := by
        funext j
        by_cases k : j = i <;> simp [path,k]
      simpa only [e] using l
  exact step Finset.univ z hz (by simp)

open MeasureTheory

variable [FirstCountableTopology E] {ι : Type} [Fintype ι] {G : E → (ι → ℝ) → ℂ}

theorem compact (h : ∀ y, Linear (fun x => G x y))
    (c : ∀ x, Continuous (G x)) (a : ∀ x, Integrable (G x))
    {K : Set (ι → ℝ)} (k : IsCompact K) :
    Linear (fun x => ∫ y in K, G x y) := by
  choose L e using h
  let T : K → E →L[ℝ] ℂ := fun y => L y.val
  have u : UniformEquicontinuous (DFunLike.coe ∘ T) := by
    apply PolynormableSpace.banach_steinhaus
    intro x
    have := isCompact_iff_compactSpace.mp k
    have j : Continuous (fun i : K => T i x) := by
      simp only [T,e]
      exact (c x).comp continuous_subtype_val
    exact (isCompact_range j).isVonNBounded ℝ
  have l : Continuous (fun x => ∫ y in K, G x y) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have b : Integrable (fun y => 1 + ‖G x y‖) (volume.restrict K) :=
      (integrableOn_const k.measure_lt_top.ne).add (a x).norm.integrableOn
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun t => (a t).integrableOn.aestronglyMeasurable)
      ?_ b (Eventually.of_forall fun y => by
        simp only [← e]
        exact (L y).continuous.tendsto x)
    filter_upwards [equicontinuousAt_iff_right.mp (u.equicontinuous x) 1 zero_lt_one] with t ht
    filter_upwards [ae_restrict_mem k.measurableSet] with y hy
    have q : dist (L y x) (L y t) < 1 := ht ⟨y,hy⟩
    rw [e,e,dist_comm,dist_eq_norm] at q
    exact (norm_le_norm_sub_add _ _).trans (add_le_add q.le le_rfl)
  refine ⟨{ toFun := fun x => ∫ y in K, G x y
            map_add' := ?_
            map_smul' := ?_
            cont := l },fun _ => rfl⟩
  · intro x y
    have j (z : ι → ℝ) : G (x+y) z = G x z + G y z := by simp only [← e,map_add]
    simp_rw [j]
    exact integral_add (a x).integrableOn (a y).integrableOn
  · intro r x
    have j (z : ι → ℝ) : G (r • x) z = r • G x z := by simp only [← e,map_smul]
    simp_rw [j]
    exact integral_smul _ _

theorem integrate (h : ∀ y, Linear (fun x => G x y))
    (c : ∀ x, Continuous (G x)) (a : ∀ x, Integrable (G x)) :
    Linear (fun x => ∫ y, G x y) := by
  let K (n : ℕ) := closedBall (0:ι → ℝ) (n:ℝ)
  have j : Monotone K := fun _ _ q => closedBall_subset_closedBall (Nat.cast_le.mpr q)
  refine limit (l := atTop) (F := fun n x => ∫ y in K n, G x y)
    (fun n => compact h c a (isCompact_closedBall _ _)) ?_
  intro x
  have v := tendsto_setIntegral_of_monotone (fun n => measurableSet_closedBall) j
    (a x).integrableOn
  rwa [show ⋃ n, K n = univ from iUnion_closedBall_nat _,setIntegral_univ] at v

/-- A test parameter can be varied after taking the real-time boundary.
No common polynomial growth constants for different parameters are required. -/
theorem boundary {M : E → FiniteIdentity.Moments ι} {L : E → FiniteIdentity.Distribution ι}
    (r : ∀ x, FiniteIdentity.Represents (M x) (L x))
    (b : ∀ s : ι → ℝ, (∀ i, 0 < s i) → Linear (fun x => M x s))
    (p : FiniteEdge.Test ι) : Linear (fun x => L x p) := by
  choose W a e i t using r
  have v (s : ι → ℝ) (hs : ∀ i, 0 < s i) : Linear (fun x => W x (FiniteTube.axis s)) := by
    simp_rw [fun x => e x s hs]
    exact b s hs
  let J (y : ℝ) (x : E) := SchwartzEdge.pairing (FiniteEdge.slice (W x)) p y
  have z (y : ℝ) (q : y ∈ Ioc (0:ℝ) 1) : Linear (J y) := by
    apply integrate (G := fun x w => p w * FiniteEdge.slice (W x) y w) _ _ (fun x => i x p y q.1 q.2)
    · exact fun w => Linear.smul (p w) (joint a v (FiniteEdge.mem q.1 w))
    · intro x
      refine p.continuous.mul ((a x).continuousOn.comp_continuous ?_ ?_)
      · exact FiniteEdge.embed.continuous.add continuous_const
      · exact fun w => FiniteEdge.mem q.1 w
  refine limit (l := 𝓝[>] (0:ℝ)) (F := fun y => if y ∈ Ioc 0 1 then J y else J 1)
    (fun y => by split; exact z y (by assumption); exact z 1 ⟨zero_lt_one,le_rfl⟩) ?_
  intro x
  refine (t x p).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
  rw [if_pos hy]

end
end FromAxioms.ParameterTube
