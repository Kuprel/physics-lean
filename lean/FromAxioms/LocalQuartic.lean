import FromAxioms.HermiteResponse
import FromAxioms.QuarticTori

/-!
# A local weak-coupling criterion on the two-dimensional lattice

For the observation P f, the covariance displacement is f itself. Only
the support of f enters the three averages below. Thus no decay estimate
between arbitrary pairs of inserted vertices is needed for this argument.
-/
namespace FromAxioms.LocalQuartic
open GaussianVertex ProbabilityTheory MeasureTheory StableTilt GibbsShift HermiteResponse
open QuarticLattice QuarticGibbs
noncomputable section

section Derivatives
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] {μ : Measure E} [IsGaussian μ]
  (G : Grid μ ι) (v : E)

def cubic (x : E) := ∑ i, 4*G.w i*G.field i v *
  ((G.field i x)^3 - 3*Var[G.field i; μ] * G.field i x)

def quadratic (x : E) := ∑ i, 12*G.w i*(G.field i v)^2 *
  ((G.field i x)^2 - Var[G.field i; μ])

def linear (x : E) := ∑ i, 24*G.w i*(G.field i v)^3 * G.field i x

def top := ∑ i, G.w i * (G.field i v)^4

theorem derivatives :
    Quartic μ v G.action (cubic G v) (quadratic G v) (linear G v) (24 * top G v) := by
  refine ⟨G.stable,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold cubic
    apply Test.sum
    intro i
    have u := Test.linear μ v (G.field i)
    exact (Test.const μ v _).mul ((u.pow 3).sub ((Test.const μ v _).mul u))
  · unfold quadratic
    apply Test.sum
    intro i
    exact (Test.const μ v _).mul (((Test.linear μ v (G.field i)).pow 2).sub (Test.const μ v _))
  · unfold linear
    apply Test.sum
    intro i
    exact (Test.const μ v _).mul (Test.linear μ v (G.field i))
  · intro x s
    unfold Grid.action Grid.vertex wick cubic
    refine HasDerivAt.fun_sum (A := fun i (r : ℝ) => G.w i *
      ((G.field i (x+r • v))^4 - 6*Var[G.field i; μ] * (G.field i (x+r • v))^2 +
        3*Var[G.field i; μ] ^ 2)) (fun i _ => ?_)
    have d := direction (G.field i) v x s
    have h := ((((d.fun_pow 4).fun_sub ((d.fun_pow 2).const_mul (6*Var[G.field i; μ]))).add_const
      (3*Var[G.field i; μ] ^ 2)).const_mul (G.w i))
    convert h using 1 <;> try rfl
    push_cast
    ring
  · intro x s
    unfold cubic quadratic
    refine HasDerivAt.fun_sum (A := fun i (r : ℝ) => 4*G.w i*G.field i v *
      ((G.field i (x+r • v))^3 - 3*Var[G.field i; μ] * G.field i (x+r • v))) (fun i _ => ?_)
    have d := direction (G.field i) v x s
    have h := ((d.fun_pow 3).fun_sub (d.const_mul (3*Var[G.field i; μ]))).const_mul
      (4*G.w i*G.field i v)
    convert h using 1 <;> try rfl
    push_cast
    ring
  · intro x s
    unfold quadratic linear
    refine HasDerivAt.fun_sum (A := fun i (r : ℝ) => 12*G.w i*(G.field i v)^2 *
      ((G.field i (x+r • v))^2 - Var[G.field i; μ])) (fun i _ => ?_)
    have d := direction (G.field i) v x s
    have h := ((d.fun_pow 2).sub_const Var[G.field i; μ]).const_mul (12*G.w i*(G.field i v)^2)
    convert h using 1 <;> try rfl
    push_cast
    ring
  · intro x s
    unfold linear top
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum (A := fun i (r : ℝ) => 24*G.w i*(G.field i v)^3 *
        G.field i (x+r • v)) (fun i _ => ?_)
    have h := (direction (G.field i) v x s).const_mul (24*G.w i*(G.field i v)^3)
    convert h using 1 <;> try rfl
    ring
end Derivatives

variable {n : ℕ} {m t : ℝ}

def vector (f : Site n → ℝ) : Space n := WithLp.toLp 2 f

theorem pairing (hm : 0 < m) (f : Site n → ℝ) (Y : StrongDual ℝ (Space n)) :
    Y (vector f) = cov[probe n m f,Y; law n m] := by
  let b := EuclideanSpace.basisFun (Site n) ℝ
  let a := fun i => Y (b i)
  let G := grid n m
  have e (x : Space n) : Y x = ∑ i, a i * G.field i x := by
    conv_lhs => rw [← b.sum_repr x,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [e,show ⇑Y = _ from funext e,covariance_fun_sum_right
    (X := fun i x => a i * G.field i x)
    (fun i => (IsGaussian.memLp_dual _ (G.field i) 2 (by simp)).const_mul _)
    (IsGaussian.memLp_dual _ _ _ (by simp))]
  simp_rw [covariance_const_mul_right]
  unfold G
  simp_rw [propagator hm]
  rfl

def control (m t : ℝ) (f : Site n → ℝ) :=
  let G := grid n m
  let v := vector f
  mean (law n m) G.action (fun x =>
    cost (cubic G v x) (quadratic G v x) (linear G v x)) t

theorem estimate (hm : 0 < m) {f : Site n → ℝ} (hf : Plateau f)
    (ht : 0 ≤ t) (hl : t ≤ 1) :
    fourth m f t ≤ -24*t + t^2 * control m t f := by
  have e : top (grid n m) (vector f) = (grid n m).overlap (probe n m f) := by
    unfold Grid.overlap
    simp_rw [propagator hm]
    rfl
  have q := derivatives (grid n m) (vector f)
  have l := HermiteResponse.bound q (probe n m f) (centered n m) (pairing hm f) ht hl
  rw [e] at l
  refine l.trans (add_le_add ?_ le_rfl)
  nlinarith only [mul_le_mul_of_nonneg_left (overlap hm hf) ht]

theorem strict (hm : 0 < m) {f : Site n → ℝ} (hf : Plateau f)
    (ht : 0 < t) (hl : t ≤ 1) (hc : t * control m t f ≤ 12) :
    fourth m f t ≤ -12*t :=
  (estimate hm hf ht.le hl).trans (by linarith only [mul_le_mul_of_nonneg_left hc ht.le])

open SchwingerLimit SchwingerData QuarticLimit Filter

/-- Only the chosen coupling, a single smearing and a fixed local
moment estimate enter this passage to the simultaneous limit. -/
theorem limit {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
    [ContinuousConstSMul ℂ B] {D : Data V B P Q} {l : Filter ℕ} [l.NeBot]
    (A : Family l D) (hm : 0 < m) (ht : 0 < t) (hl : t ≤ 1)
    {f : ∀ n, Site n → ℝ} (hf : ∀ᶠ n in l, Plateau (f n))
    (hc : ∀ᶠ n in l, t * control m t (f n) ≤ 12)
    {two four : D.laplace} (h₂ : Matches A m t f 2 two) (h₄ : Matches A m t f 4 four) :
    (A.result.W four.val).re - 3*(A.result.W two.val).re^2 ≤ -12*t ∧ -12*t < 0 := by
  refine ⟨le_of_tendsto ((QuarticLimit.moments A h₄).sub
    (((QuarticLimit.moments A h₂).pow 2).const_mul 3)) ?_,mul_neg_of_neg_of_pos (by norm_num) ht⟩
  filter_upwards [(hf.and hc).filter_mono (refines l)] with n hn
  exact strict hm hn.1 ht hl hn.2

end
end FromAxioms.LocalQuartic
