import FromAxioms.BulkCorrelations

/-!
# A common non-Gaussian, reflection-positive bulk moment limit

Every torus carries the full interaction. The state uses a single
ultrafilter along simultaneous mesh and volume removal. Its algebra
contains polynomials in all sampled bounded-density tests with uniformly
bounded mass. The correlation estimates hold in this same state.

No uniqueness of the cluster point or spacetime covariance is presumed.
Identifying continuum test functions modulo discretization and verifying
the remaining field axioms are separate issues.
-/
namespace FromAxioms.BulkState
open QuarticGibbs QuarticLattice StableTilt SchwingerLimit Real Filter Topology
open MeasureTheory ProbabilityTheory
open SmearFourth (Weak E)
open PolynomialComparison (X)
open BulkCorrelations (Sample)
open QuarticTori (sizes)
noncomputable section

abbrev Family := ∀ n, Space n → ℝ
variable {t : ℝ} (ht : Weak t)

structure Good (t : ℝ) (F : Family) : Prop where
  obs : ∀ n, Observable (law n 1) (F n)
  moments : ∀ k : ℕ, ∃ B : ℝ, ∀ n, E t (fun x => (F n x^k)^2) ≤ B

namespace Good
variable {F G : Family}

include ht in
theorem const (a : ℝ) : Good t (fun _ _ => a) :=
  ⟨fun _ => Observable.const _ _,fun k => ⟨(a^k)^2,fun n =>
    (HermiteResponse.const (grid n 1).stable ht.1.le _).le⟩⟩

private theorem point {a b : ℝ} (k : ℕ) :
    ((a+b)^k)^2 ≤ (2^k:ℝ)^2 * ((a^k)^2 + (b^k)^2) := by
  have e : |a+b| ≤ 2 * max |a| |b| := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  rw [← sq_abs,abs_pow]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) e k) 2).trans
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h,← abs_pow,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,← abs_pow,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

include ht in
theorem add (f : Good t F) (g : Good t G) : Good t (F+G) := by
  refine ⟨fun n => (f.obs n).add (g.obs n),fun k => ?_⟩
  obtain ⟨A,u⟩ := f.moments k
  obtain ⟨B,v⟩ := g.moments k
  refine ⟨(2^k:ℝ)^2 * (A+B),fun n => ?_⟩
  have a := ((f.obs n).pow k).pow 2
  have b := ((g.obs n).pow k).pow 2
  have s := (grid n 1).stable
  have p := HermiteResponse.mono s ht.1.le ((((f.obs n).add (g.obs n)).pow k).pow 2)
    ((Observable.const _ ((2^k:ℝ)^2)).mul (a.add b)) (fun _ => point k)
  rw [HermiteResponse.scale,HermiteResponse.add s ht.1.le a b] at p
  exact p.trans (mul_le_mul_of_nonneg_left (add_le_add (u n) (v n)) (sq_nonneg _))

include ht in
theorem mul (f : Good t F) (g : Good t G) : Good t (F*G) := by
  refine ⟨fun n => (f.obs n).mul (g.obs n),fun k => ?_⟩
  obtain ⟨A,u⟩ := f.moments (k*2)
  obtain ⟨B,v⟩ := g.moments (k*2)
  refine ⟨A+B,fun n => ?_⟩
  have a := ((f.obs n).pow (k*2)).pow 2
  have b := ((g.obs n).pow (k*2)).pow 2
  have s := (grid n 1).stable
  refine le_trans ?_ (add_le_add (u n) (v n))
  unfold E
  rw [← HermiteResponse.add s ht.1.le a b]
  apply HermiteResponse.mono s ht.1.le ((((f.obs n).mul (g.obs n)).pow k).pow 2) (a.add b)
  intro x
  simp only [mul_pow,pow_mul]
  linarith only [sq_nonneg ((F n x^k)^2 - (G n x^k)^2),sq_nonneg ((F n x^k)^2),
    sq_nonneg ((G n x^k)^2)]
end Good

def algebra : Subalgebra ℝ Family where
  carrier := {F | Good t F}
  add_mem' := Good.add ht
  mul_mem' := Good.mul ht
  algebraMap_mem' := Good.const ht

variable {M : ℝ} {f g : ∀ n, Site n → ℝ}
def field (h : ∀ n, Sample M (f n)) : algebra ht := by
  refine ⟨fun n => X (f n),show Good t _ from ⟨fun n => ?_,fun k => ?_⟩⟩
  · exact (PolynomialComparison.insertion (BulkCorrelations.model n ht) (h n).pos).poly.cone.obs
  · refine ⟨PowerClustering.gauss (M*(M+M)) (k*2),fun n => ?_⟩
    simpa only [pow_mul] using BulkCorrelations.powers ht (h n) (k*2)

def eval (F : algebra ht) (n : ℕ) := E t (F.val n)

theorem obs (F : algebra ht) (n : ℕ) : Observable (law n 1) (F.val n) :=
  (show Good t F.val from F.property).obs n

theorem absolute (F : algebra ht) : ∃ B, ∀ n, |eval ht F n| ≤ B := by
  obtain ⟨B,h⟩ := (show Good t F.val from F.property).moments 1
  refine ⟨B+1,fun n => ?_⟩
  have s := (grid n 1).stable
  have a := obs ht F n
  have b : E t (fun x => F.val n x^2) ≤ B := by simpa only [pow_one] using h n
  have c (u : ℝ) (hu : u^2 = 1) : u * eval ht F n ≤ B+1 := by
    have q := HermiteResponse.mono s ht.1.le ((Observable.const _ u).mul a)
      ((a.pow 2).add (Observable.const _ 1))
      (fun x => by linarith only [sq_nonneg (F.val n x-u),hu,sq_nonneg (F.val n x)])
    rw [HermiteResponse.scale,HermiteResponse.add s ht.1.le (a.pow 2) (Observable.const _ _),
      HermiteResponse.const s ht.1.le] at q
    exact q.trans (add_le_add_left b 1)
  exact abs_le.mpr ⟨by linarith only [c (-1) (by norm_num)],by simpa using c 1 (by norm_num)⟩

theorem converges (F : algebra ht) :
    ∃ y, Tendsto (eval ht F) (along sizes) (𝓝 y) := by
  obtain ⟨B,h⟩ := absolute ht F
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:ℝ) B).ultrafilter_le_nhds'
    ((Ultrafilter.of sizes).map (eval ht F)) (by
      rw [Ultrafilter.mem_map]
      change ∀ᶠ i in along sizes, eval ht F i ∈ Metric.closedBall 0 B
      exact Eventually.of_forall fun i => by simpa [Metric.mem_closedBall] using h i)
  rw [Ultrafilter.coe_map] at hy
  exact ⟨y,hy⟩

def state : algebra ht →ₗ[ℝ] ℝ where
  toFun F := (converges ht F).choose
  map_add' F G := by
    have e : eval ht (F+G) = fun n => eval ht F n + eval ht G n := by
      funext n
      exact HermiteResponse.add (grid n 1).stable ht.1.le
        ((show Good t F.val from F.property).obs n) ((show Good t G.val from G.property).obs n)
    exact tendsto_nhds_unique (converges ht (F+G)).choose_spec
      (e.symm ▸ ((converges ht F).choose_spec.add (converges ht G).choose_spec))
  map_smul' r F := by
    have e : eval ht (r • F) = fun n => r * eval ht F n := by
      funext n
      exact HermiteResponse.scale (f := F.val n) r
    exact tendsto_nhds_unique (converges ht (r • F)).choose_spec
      (e.symm ▸ ((converges ht F).choose_spec.const_mul r))

theorem tendsto (F : algebra ht) :
    Tendsto (eval ht F) (along sizes) (𝓝 (state ht F)) := (converges ht F).choose_spec

theorem normalized : state ht 1 = 1 := by
  have e : eval ht 1 = fun _ => 1 := funext fun n => HermiteResponse.const (grid n 1).stable ht.1.le 1
  have p := tendsto ht 1
  rw [e] at p
  exact tendsto_nhds_unique p tendsto_const_nhds

theorem positive (F : algebra ht) : 0 ≤ state ht (F^2) := by
  apply ge_of_tendsto (tendsto ht _)
  refine Eventually.of_forall fun n => ?_
  have o := (show Good t F.val from F.property).obs n
  rw [← HermiteResponse.const (grid n 1).stable ht.1.le 0]
  exact HermiteResponse.mono (grid n 1).stable ht.1.le (Observable.const _ _) (o.pow 2)
    (fun _ => sq_nonneg _)

theorem centered (h : ∀ n, Sample M (f n)) : state ht (field ht h) = 0 := by
  apply tendsto_nhds_unique (tendsto ht _)
  have e : eval ht (field ht h) = fun _ => 0 := by
    funext n
    have b := BulkCorrelations.powers ht (h n) 1
    simp only [pow_one,PowerClustering.gauss] at b
    refine le_antisymm b ?_
    change 0 ≤ E t (X (f n))
    rw [← BulkCorrelations.read ht]
    exact PolynomialComparison.pos _ le_rfl (PolynomialComparison.insertion _ (h n).pos).poly
  rw [e]
  exact tendsto_const_nhds

def sample : algebra ht := field ht BulkCorrelations.smooth

theorem strict :
    state ht (sample ht^4) - 3*(state ht (sample ht^2))^2 ≤ -12*PositiveSmear.floor*t ∧
      -12*PositiveSmear.floor*t < 0 := by
  refine ⟨le_of_tendsto ((tendsto ht _).sub (((tendsto ht _).pow 2).const_mul 3))
    (Eventually.of_forall fun n => ?_),mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) PositiveSmear.floor_pos) ht.1⟩
  have e : ⇑(SmearFourth.X n) = X (PositiveSmear.f n) := funext SmearFourth.expansion
  have v := SmearFourth.strict ht n
  unfold Grid.connected Grid.moment at v
  simp_rw [e] at v
  exact v

theorem cluster (h : ∀ n, Sample M (f n)) (u : ∀ n, Sample M (g n))
    {R : ℝ} (p : 1 ≤ R) (s : ∀ᶠ n in sizes, BulkCorrelations.Apart R (f n) (g n))
    (k l : ℕ) :
    let C := state ht (field ht h ^ k * field ht u ^ l) -
      state ht (field ht h ^ k) * state ht (field ht u ^ l)
    0 ≤ C ∧ C ≤ (PowerClustering.coeff (M*(M+M)) l k * M^2 * 110657)*exp (-R/16) := by
  have a := (tendsto ht (field ht h ^ k * field ht u ^ l)).sub
    ((tendsto ht (field ht h ^ k)).mul (tendsto ht (field ht u ^ l)))
  refine ⟨ge_of_tendsto a ?_,le_of_tendsto a ?_⟩
  · filter_upwards [s.filter_mono (refines _)] with n hn
    exact (BulkCorrelations.uniform ht (h n) (u n) p hn k l).1
  filter_upwards [s.filter_mono (refines _)] with n hn
  exact (BulkCorrelations.uniform ht (h n) (u n) p hn k l).2

open QuarticReflection MirrorState
open scoped ComplexConjugate

theorem reflection (A : algebra ht) (F : ∀ n, TestR n) (hf : ∀ n, Measurable (F n))
    (pairing : ∀ᶠ n in sizes, A.val n = MirrorState.pair (F n)) :
    0 ≤ state ht A := by
  apply ge_of_tendsto (tendsto ht _)
  filter_upwards [(QuarticTori.even.and pairing).filter_mono (refines _)] with n hn
  let G : Test n := fun x => (F n x : ℂ)
  have e : insertion G = fun x => (A.val n x : ℂ) := by
    rw [hn.2]
    funext x
    simp [insertion,G,MirrorState.pair]
  have h : Integrable (insertion G) (law n 1) := by
    rw [e]; exact (obs ht A n).int.ofReal
  have b := QuarticReflection.reflection zero_lt_one hn.1 ht.1.le G
    (Complex.measurable_ofReal.comp (hf n)) h
  unfold QuarticReflection.form at b
  simp only [e,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re] at b
  exact b

/-- The interaction occupies the entire growing square in this limit. -/
theorem cutoffs :
    Tendsto spacing (along sizes) (𝓝 0) ∧
    Tendsto (fun n => (Fintype.card (Axis n) : ℝ)*spacing n) (along sizes) atTop :=
  ⟨remove_cutoffs.1.mono_left ((refines sizes).trans QuarticTori.large),
    remove_cutoffs.2.mono_left ((refines sizes).trans QuarticTori.large)⟩

theorem sampled :
    ∀ᶠ n in along sizes, (sample ht).val n =
      X (fun i : Site n => spacing n^2 * SmoothProbe.profile
        (SmoothProbe.coord i.1,SmoothProbe.coord i.2)) := by
  filter_upwards [(eventually_ge_atTop 2).filter_mono
    ((refines sizes).trans QuarticTori.large)] with n hn
  change X (PositiveSmear.f n) = _
  apply congrArg X
  funext i
  rw [PositiveSmear.f,SmoothProbe.sampling hn]

/-- All properties hold for a common interval, a common ultrafilter
and the same linear functional, without extra estimates on the law. -/
theorem construction :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
      state ht 1 = 1 ∧ (∀ F, 0 ≤ state ht (F^2)) ∧
      (∀ F, Tendsto (eval ht F) (along sizes) (𝓝 (state ht F))) ∧
      (∀ A : algebra ht, ∀ F : ∀ n, TestR n, (∀ n, Measurable (F n)) →
        (∀ᶠ n in sizes, A.val n = MirrorState.pair (F n)) → 0 ≤ state ht A) ∧
      state ht (sample ht) = 0 ∧
      state ht (sample ht^4) - 3*(state ht (sample ht^2))^2 < 0 ∧
      (∀ M : ℝ, ∀ f g : ∀ n, Site n → ℝ, ∀ h : ∀ n, Sample M (f n),
        ∀ u : ∀ n, Sample M (g n), ∀ R : ℝ, 1 ≤ R →
        (∀ᶠ n in sizes, BulkCorrelations.Apart R (f n) (g n)) → ∀ k l : ℕ,
        |state ht (field ht h ^ k * field ht u ^ l) -
          state ht (field ht h ^ k) * state ht (field ht u ^ l)| ≤
            (PowerClustering.coeff (M*(M+M)) l k * M^2 * 110657)*exp (-R/16)) := by
  obtain ⟨ε,h,p⟩ := SmearFourth.interval
  refine ⟨ε,h,fun t u => ?_⟩
  let v := p t u
  refine ⟨v,normalized v,positive v,tendsto v,reflection v,
    centered v BulkCorrelations.smooth,(strict v).1.trans_lt (strict v).2,?_⟩
  intro M f g h k R hr s i j
  have z := cluster v h k hr s i j
  rw [abs_of_nonneg z.1]
  exact z.2

end
end FromAxioms.BulkState
