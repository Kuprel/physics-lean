import FromAxioms.WickPatches
import FromAxioms.SmearedQuartic

/-!
# Normalized patches under orthogonal changes of coordinates

The weight of each patch and the normal-ordering counterterm both
depend on the mesh. Pass them jointly with the Gaussian vector.
-/
namespace FromAxioms.PatchLimit
open Filter Topology Finset MeasureTheory ProbabilityTheory
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coeff size size_pos)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open GaussianVectors (Vec samples continuum)
open SmearedQuartic (values renorm diag counters)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {m : ℝ}

section
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]

theorem freeze (ν : ProbabilityMeasure (Vec I)) (c : P)
    (F : (Vec I × P) →ᵇ ℝ) :
    (∫ z, F z ∂(ν.prod (diracProba c) : Measure (Vec I × P))) =
      ∫ x, F (x,c) ∂(ν : Measure (Vec I)) := by
  rw [ProbabilityMeasure.toMeasure_prod]
  change (∫ z, F z ∂(ν : Measure (Vec I)).prod (Measure.dirac c)) = _
  rw [Measure.prod_dirac,integral_map (by fun_prop) F.continuous.aestronglyMeasurable]

theorem vary (hm : 1 ≤ m) (f : I → Test) (R : Rotation)
    {c : P} {u : ℕ → P} (h : Tendsto u atTop (𝓝 c))
    (F : (Vec I × P) →ᵇ ℝ) :
    let g := fun i => pull R (f i)
    Tendsto (fun n => ∫ x, F (values g n x,u n) ∂law n m) atTop
      (𝓝 (∫ x, F (x,c) ∂(continuum hm f : Measure (Vec I)))) := by
  intro g
  have d := continuous_diracProba.continuousAt.tendsto.comp h
  have v : Tendsto (fun n => (samples m g n).prod (diracProba (u n))) atTop
      (𝓝 ((continuum hm f).prod (diracProba (c)))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((GaussianVectors.rotated hm f R).prodMk_nhds d)
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp v F
  simp_rw [freeze] at l
  refine l.congr' (Eventually.of_forall fun n => ?_)
  change (∫ y, F (y,u n) ∂(law n m).map (values g n)) = _
  exact integral_map (values g n).measurable.aemeasurable
    (F.continuous.comp (continuous_id.prodMk (continuous_const (y := u n)))).aestronglyMeasurable
end

def mass (f : Test) (n : ℕ) := ∑ i : Site n, coeff f i

theorem integral (R : Rotation) (f : Test) :
    Tendsto (mass (pull R f)) atTop (𝓝 (∫ x, f x)) := by
  have h : (∫ x, pull R f x) = (∫ x, f x) :=
    (FreeKernel.preserving R).integral_comp (FreeKernel.act R).toHomeomorph.measurableEmbedding f
  rw [← h]
  exact PlaneMesh.limit (F := fun _ i => pull R f (point i))
    (size_pos (pull R f)) (fun _ i => FreeKernel.decay _ _)
    (fun x => (pull R f).continuous.continuousAt.tendsto.comp (PlaneMesh.precise x))

def prob (f : Test) (n : ℕ) (i : Site n) := (mass f n)⁻¹ * coeff f i

omit [Fintype J] in
theorem normalized (f : J → Test) (a : J) (m : ℝ) (x : Space n) :
    WickPatches.average (fun j => prob (f j) n) (grid n m).field a x =
      (mass (f a) n)⁻¹ * field (f a) n x := by
  rw [WickPatches.average,_root_.sum_apply,FreeKernel.eval,PolynomialComparison.X,mul_sum]
  apply sum_congr rfl
  intro i _
  exact mul_assoc _ _ _

theorem patch (f : J → Test) (m : ℝ) (x : Space n) :
    CappedWeight.coarse m (fun j => mass (f j) n) (fun j => prob (f j) n) x =
      ∑ j, ((mass (f j) n)⁻¹)^3 * wick (diag m f n j) (values f n x j) := by
  unfold CappedWeight.coarse WickPatches.action
  apply sum_congr rfl
  intro j _
  have e := funext (normalized (n := n) f j m)
  rw [WickProjection.W,e,variance_const_mul,SmearedQuartic.value]
  unfold SmearedQuartic.diag wick
  by_cases z : mass (f j) n = 0
  · simp [z]
  field_simp

end
end FromAxioms.PatchLimit

namespace FromAxioms.PatchLimit
open Filter Topology Finset MeasureTheory ProbabilityTheory
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coeff size size_pos)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open GaussianVectors (Vec samples continuum)
open SmearedQuartic (values renorm diag counters)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {m : ℝ}

abbrev Param (J : Type) := (J → ℝ) × (J → ℝ)

def coord (g : J → Test) (m : ℝ) (n : ℕ) : Param J :=
  (fun j => ((mass (g j) n)⁻¹)^3, SmearedQuartic.diag m g n)

def target (g : J → Test) (hm : 1 ≤ m) : Param J :=
  (fun j => ((∫ x, g j x)⁻¹)^3, renorm hm g)

omit [Fintype J] in
theorem parameters (hm : 1 ≤ m) (g : J → Test) (R : Rotation)
    (h : ∀ j, (∫ x, g j x) ≠ 0) :
    Tendsto (coord (fun j => pull R (g j)) m) atTop (𝓝 (target g hm)) :=
  (tendsto_pi_nhds.mpr (fun j => ((integral R (g j)).inv₀ (h j)).pow 3)).prodMk_nhds
    (counters hm g R)

def left (z : Vec (I ⊕ J)) : Vec I := WithLp.toLp 2 (fun i => z (.inl i))

omit [Fintype I] [Fintype J] in
theorem left_cont : Continuous (left : Vec (I ⊕ J) → Vec I) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => PiLp.continuous_apply _ _ _

def energy (c : Param J) (z : Vec (I ⊕ J)) :=
  ∑ j, c.1 j * wick (c.2 j) (z (.inr j))

def bounded (t : ℝ) {K : ℝ} (b : 0 < K) (F : Vec I →ᵇ ℝ) :
    (Vec (I ⊕ J) × Param J) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => F (left z.1) * min K (Real.exp (-t * energy z.2 z.1)),by
      apply (F.continuous.comp (left_cont.comp continuous_fst)).mul
      unfold energy wick
      fun_prop⟩
    (‖F‖ * K + ‖F‖ * K) (by
      have h (z : Vec (I ⊕ J) × Param J) :
          ‖F (left z.1) * min K (Real.exp (-t * energy z.2 z.1))‖ ≤ ‖F‖ * K := by
        rw [norm_mul]
        refine mul_le_mul (F.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min b.le (Real.exp_pos _).le)]
        exact min_le_left _ _
      intro x y
      exact (dist_le_norm_add_norm _ _).trans (add_le_add (h x) (h y)))

def capped (m t K : ℝ) (f : I → Test) (g : J → Test) (F : Vec I →ᵇ ℝ) (n : ℕ) :=
  ∫ x, F (values f n x) * min K (Real.exp (-t *
    CappedWeight.coarse m (fun j => mass (g j) n) (fun j => prob (g j) n) x)) ∂law n m

theorem rotated (hm : 1 ≤ m) (t : ℝ) {K : ℝ} (b : 0 < K)
    (f : I → Test) (g : J → Test) (h : ∀ j, (∫ x, g j x) ≠ 0)
    (R : Rotation) (F : Vec I →ᵇ ℝ) :
    Tendsto (capped m t K (fun i => pull R (f i)) (fun j => pull R (g j)) F)
      atTop (𝓝 (∫ z, bounded t b F (z,target g hm)
        ∂(continuum hm (Sum.elim f g) : Measure (Vec (I ⊕ J))))) := by
  have a := vary hm (Sum.elim f g) R (parameters hm g R h) (bounded t b F)
  refine a.congr' (Eventually.of_forall fun n => ?_)
  unfold capped
  simp_rw [patch]
  rfl

end
end FromAxioms.PatchLimit

namespace FromAxioms.PatchLimit
open Filter Topology Finset MeasureTheory ProbabilityTheory
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coeff size size_pos)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open GaussianVectors (Vec samples continuum)
open SmearedQuartic (values renorm diag counters)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {m : ℝ}

open FreeKernel (act)
open scoped Manifold ContDiff

structure Tiles (f : Test) (g : J → Test) : Prop where
  pos : ∀ j x, 0 ≤ g j x
  mass : ∀ j, 0 < ∫ x, g j x
  sum : ∀ x, ∑ j, g j x = f x

def Narrow (g : J → Test) (R : Rotation) (δ : ℝ) :=
  ∀ j x y, g j x ≠ 0 → g j y ≠ 0 →
    dist ((act R).symm x) ((act R).symm y) < δ

/-- One partition works in the two frames being compared. Keep just
the nonzero pieces so every limiting normalization is positive. -/
theorem split (f : Test) (c : HasCompactSupport (fun x => f x)) (b : ∀ x, 0 ≤ f x)
    (R S : Rotation) {δ : ℝ} (p : 0 < δ) :
    ∃ (K : Type) (_ : Fintype K) (g : K → Test), Tiles f g ∧ Narrow g R δ ∧ Narrow g S δ := by
  classical
  let V (R : Rotation) (x : Plane) :=
    (act R).symm ⁻¹' Metric.ball ((act R).symm x) (δ/2)
  let U (x : Plane) := V R x ∩ V S x
  have o (x : Plane) : IsOpen (U x) :=
    (Metric.isOpen_ball.preimage (act R).symm.continuous).inter
      (Metric.isOpen_ball.preimage (act S).symm.continuous)
  have a : tsupport (fun x => f x) ⊆ ⋃ x, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos p),Metric.mem_ball_self (half_pos p)⟩
  obtain ⟨s,r⟩ := c.isCompact.elim_finite_subcover U o a
  have h : tsupport (fun x => f x) ⊆ ⋃ j : s, U j := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (r hx)
    obtain ⟨hj,v⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨⟨j,hj⟩,v⟩
  obtain ⟨q,u⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Plane)
    c.isCompact.isClosed (fun j : s => U j) (fun j => o j) h
  let g (j : s) : Test := (c.mul_right (f' := ⇑(q j))).toSchwartzMap
    ((f.smooth ⊤).mul (contMDiff_iff_contDiff.mp (q j).contMDiff))
  have v (j : s) (x : Plane) : g j x = f x * q j x := rfl
  have nn (j : s) (x : Plane) : 0 ≤ g j x := mul_nonneg (b x) (q.nonneg j x)
  have inside (j : s) (x : Plane) (hx : g j x ≠ 0) : x ∈ U j :=
    u j (subset_tsupport _ (show q j x ≠ 0 from fun z => hx (by rw [v,z,mul_zero])))
  have near {R : Rotation} {x y z : Plane} (hx : x ∈ V R z) (hy : y ∈ V R z) :
      dist ((act R).symm x) ((act R).symm y) < δ :=
    (dist_triangle _ ((act R).symm z) _).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hx)
        ((dist_comm _ _).trans_lt (Metric.mem_ball.mp hy))).trans_eq (add_halves δ))
  let t := univ.filter (fun j : s => ∃ x, g j x ≠ 0)
  refine ⟨↥t,inferInstance,fun j => g j,⟨fun j => nn j,?_,?_⟩,?_,?_⟩
  · intro j
    obtain ⟨x,hx⟩ := (mem_filter.mp j.property).2
    exact integral_pos_of_integrable_nonneg_nonzero (g j).continuous (g j).integrable (nn j) hx
  · intro x
    rw [← sum_subtype t (fun _ => Iff.rfl) (fun j => g j x)]
    have e : ∑ j ∈ t, g j x = ∑ j, g j x := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      exact Classical.byContradiction fun z => hj (mem_filter.mpr ⟨mem_univ _,x,z⟩)
    rw [e]
    simp_rw [v,← mul_sum]
    by_cases z : f x = 0
    · rw [z,zero_mul]
    have m := q.sum_eq_one (subset_tsupport _ (show f x ≠ 0 from z))
    rw [finsum_eq_sum_of_fintype] at m
    rw [m,mul_one]
  · exact fun j x y hx hy => near (inside j x hx).1 (inside j y hy).1
  exact fun j x y hx hy => near (inside j x hx).2 (inside j y hy).2

end
end FromAxioms.PatchLimit

namespace FromAxioms.PatchLimit
open Filter Topology Finset MeasureTheory ProbabilityTheory
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coeff size size_pos)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open GaussianVectors (Vec samples continuum)
open SmearedQuartic (values renorm diag counters)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {m : ℝ}

open FreeKernel (act)
open WickPatches (Cover Small)
variable {f : Test} {g : J → Test} {δ : ℝ}

theorem cover (a : Tiles f g) (R : Rotation) :
    let v := fun j => pull R (g j)
    ∀ᶠ n in atTop, Cover (coeff (pull R f) : Site n → ℝ)
      (fun j => mass (v j) n) (fun j => prob (v j) n) := by
  intro v
  have h : ∀ᶠ n in atTop, ∀ j, 0 < mass (v j) n :=
    eventually_all.mpr fun j => (integral R (g j)).eventually (lt_mem_nhds (a.mass j))
  filter_upwards [h] with n hn
  refine ⟨fun j => (hn j).le,?_,?_,?_⟩
  · intro j i
    exact mul_nonneg (inv_pos.mpr (hn j)).le
      (mul_nonneg (sq_nonneg _) (a.pos j (act R (point i))))
  · intro j
    simp only [prob,← mul_sum]
    exact inv_mul_cancel₀ (hn j).ne'
  intro i
  have e (j : J) : mass (v j) n * prob (v j) n i = spacing n^2 * g j (act R (point i)) := by
    rw [prob,← mul_assoc,mul_inv_cancel₀ (hn j).ne',one_mul]
    rfl
  simp_rw [e,← mul_sum,a.sum]
  rfl

omit [Fintype J] in
theorem small {R : Rotation} (h : Narrow g R δ) (n : ℕ) :
    Small (fun j => prob (pull R (g j)) n) δ := by
  intro j i k p q
  have u (i : Site n) (a : prob (pull R (g j)) n i ≠ 0) :
      g j (act R (point i)) ≠ 0 := by
    intro b
    apply a
    rw [prob,coeff,FreeKernel.pull_apply,b,mul_zero,mul_zero]
  have v := h j _ _ (u _ p) (u _ q)
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,dist_eq_norm] at v
  exact v.le

theorem local_weight (a : ∀ x, 0 ≤ f x) (b : ∀ x, f x ≤ 1) (R : Rotation) (n : ℕ) :
    WickTail.Local (coeff (pull R f) : Site n → ℝ) (16 * size (pull R f)) := by
  refine ⟨fun i => mul_nonneg (sq_nonneg _) (a _),fun i =>
    mul_le_of_le_one_right (sq_nonneg _) (b _),?_⟩
  exact (sum_le_sum fun i _ => le_abs_self _).trans (BulkDistribution.mass _ _)

end
end FromAxioms.PatchLimit

namespace FromAxioms.PatchLimit
open Filter Topology Finset MeasureTheory ProbabilityTheory
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coeff size size_pos)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open GaussianVectors (Vec samples continuum)
open SmearedQuartic (values renorm diag counters)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {m : ℝ}

open WickTail (Local)
open NelsonStability (localGrid)
open WickPatches (action)
open UniformClustering (radius)
variable {t L : ℝ} {φ : Test}

def raw (m t : ℝ) (φ : Test) (f : I → Test) (F : Vec I →ᵇ ℝ) (n : ℕ) :=
  StableTilt.raw (law n m) (action (law n m) (coeff φ) (grid n m).field)
    (fun x => F (values f n x)) t

def orient (m t : ℝ) (φ : Test) (f : I → Test) (F : Vec I →ᵇ ℝ) (R : Rotation) :=
  raw m t (pull R φ) (fun i => pull R (f i)) F

theorem approximate (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : 2*t ≤ radius)
    (c : HasCompactSupport (fun x => φ x)) (b : ∀ x, 0 ≤ φ x) (a : ∀ x, φ x ≤ 1)
    (f : I → Test) (F : Vec I →ᵇ ℝ) (R S : Rotation) {ε : ℝ} (e : 0 < ε) :
    ∃ l : ℝ, (∀ᶠ n in atTop, dist (orient m t φ f F R n) l < ε) ∧
      (∀ᶠ n in atTop, dist (orient m t φ f F S n) l < ε) := by
  let L := max (16 * size (pull R φ)) (16 * size (pull S φ))
  have hl : 0 ≤ L := le_max_of_le_left (mul_nonneg (by norm_num) (size_pos _))
  let B := ‖F‖+1
  have hp : 0 < B := by unfold B; positivity
  obtain ⟨K,δ,k,r,z⟩ := CappedWeight.uniform ht hs hl (div_pos (half_pos e) hp)
  obtain ⟨J,inst,g,u,v,w⟩ := split φ c b R S r
  let l := ∫ y, bounded t k F (y,target g hm)
    ∂(continuum hm (Sum.elim f g) : Measure (Vec (I ⊕ J)))
  have near (T : Rotation) (d : 16 * size (pull T φ) ≤ L) (s : Narrow g T δ) :
      ∀ᶠ n in atTop, dist (orient m t φ f F T n) l < ε := by
    have y := rotated hm t k f g (fun j => (u.mass j).ne') T F
    filter_upwards [cover u T,Metric.tendsto_nhds.mp y _ (half_pos e)] with n hn h
    have hw := local_weight b a T n
    have hw' : Local (coeff (pull T φ) : Site n → ℝ) L :=
      ⟨hw.nonneg,hw.cell,hw.area.trans d⟩
    have q := z hm hw' hn (small s n)
    let X := values (fun i => pull T (f i)) n
    have A : Continuous (fun x => F (X x)) := F.continuous.comp X.continuous
    have D : ∀ x, |F (X x)| ≤ B := fun x => by
      rw [← Real.norm_eq_abs]
      exact (F.norm_coe_le_norm _).trans (lt_add_one _).le
    have C := (localGrid m _ hw.nonneg).stable
    have P := WickPatches.observable (law n m) (fun j => mass (pull T (g j)) n)
      (WickPatches.average (fun j => prob (pull T (g j)) n) (grid n m).field)
    refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ h).trans_eq (add_halves ε))
    rw [Real.dist_eq]
    exact (CappedWeight.test A D C P ht k).trans
      ((mul_le_mul_of_nonneg_left q hp.le).trans_eq (mul_div_cancel₀ _ hp.ne'))
  exact ⟨l,near R (le_max_left _ _) v,near S (le_max_right _ _) w⟩

end
end FromAxioms.PatchLimit

namespace FromAxioms.PatchLimit
open Filter Topology Finset MeasureTheory ProbabilityTheory
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coeff size size_pos)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open GaussianVectors (Vec samples continuum)
open SmearedQuartic (values renorm diag counters)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {m : ℝ}

open WickTail (Local)
open NelsonStability (localGrid)
open WickPatches (action)
open UniformClustering (radius)
variable {t L : ℝ} {φ : Test}

def identity : Rotation := LinearIsometryEquiv.refl ℝ _

theorem shared {D : Type} (d : D) (v : D → ℕ → ℝ)
    (h : ∀ R S, ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, (∀ᶠ n in atTop, dist (v R n) l < ε) ∧
      (∀ᶠ n in atTop, dist (v S n) l < ε)) :
    ∃ l : ℝ, ∀ R, Tendsto (v R) atTop (𝓝 l) := by
  have c : CauchySeq (v d) := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε e
    obtain ⟨l,a,_⟩ := h d d _ (half_pos e)
    obtain ⟨N,u⟩ := eventually_atTop.mp a
    refine ⟨N,fun i p j q => ?_⟩
    exact (dist_triangle_right _ _ l).trans_lt
      ((add_lt_add (u i p) (u j q)).trans_eq (add_halves ε))
  obtain ⟨l,r⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨l,fun R => tendsto_of_tendsto_of_dist r ?_⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  obtain ⟨k,a,b⟩ := h d R _ (half_pos e)
  filter_upwards [a,b] with n p q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (dist_triangle_right _ _ k).trans_lt ((add_lt_add p q).trans_eq (add_halves ε))

theorem raw_limit (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : 2*t ≤ radius)
    (c : HasCompactSupport (fun x => φ x)) (b : ∀ x, 0 ≤ φ x) (a : ∀ x, φ x ≤ 1)
    (f : I → Test) (F : Vec I →ᵇ ℝ) :
    ∃ l : ℝ, ∀ R, Tendsto (orient m t φ f F R) atTop (𝓝 l) :=
  shared identity _ (fun R S _ => approximate hm ht hs c b a f F R S)

open QuarticPressure (price Z)

omit [Fintype I] in
theorem partition (hm : 1 ≤ m) (ht : 0 ≤ t) (b : ∀ x, 0 ≤ φ x) (a : ∀ x, φ x ≤ 1)
    (f : I → Test) (n : ℕ) :
    1 ≤ Real.exp (price * (t * (16 * size (pull identity φ)))) *
      orient m t φ f 1 identity n := by
  have hw := local_weight b a identity n
  have h := QuarticPressure.ratio hm (le_refl (0:ℝ)) UniformClustering.radius_pos.le ht
    hw.nonneg hw.cell hw.nonneg
  simp only [TiltedProjection.zero,zero_mul,sub_zero] at h
  simp_rw [abs_of_nonneg (mul_nonneg ht (hw.nonneg _)),← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.area ht) QuarticPressure.price_pos.le))
    ((localGrid m _ hw.nonneg).stable.partition ht).le)

def mean (m t : ℝ) (φ : Test) (f : I → Test) (F : Vec I →ᵇ ℝ) (n : ℕ) :=
  StableTilt.mean (law n m) (action (law n m) (coeff φ) (grid n m).field)
    (fun x => F (values f n x)) t

/-- The normalized interacting laws converge in bounded continuous tests
along the whole sequence at fixed smooth interaction profile. Rotate the
profile and all observations together to get exactly the same limit. -/
theorem local_limit (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : 2*t ≤ radius)
    (c : HasCompactSupport (fun x => φ x)) (b : ∀ x, 0 ≤ φ x) (a : ∀ x, φ x ≤ 1)
    (f : I → Test) (F : Vec I →ᵇ ℝ) :
    ∃ l : ℝ, ∀ R, Tendsto (mean m t (pull R φ) (fun i => pull R (f i)) F)
      atTop (𝓝 l) := by
  obtain ⟨v,x⟩ := raw_limit hm ht hs c b a f F
  obtain ⟨z,y⟩ := raw_limit hm ht hs c b a f 1
  have p : z ≠ 0 := by
    have u := ge_of_tendsto ((y identity).const_mul
      (Real.exp (price * (t * (16 * size (pull identity φ))))))
      (Eventually.of_forall (partition hm ht b a f))
    intro e
    rw [e,mul_zero] at u
    exact zero_lt_one.not_ge u
  exact ⟨v/z,fun R => (x R).div (y R) p⟩

end
end FromAxioms.PatchLimit
