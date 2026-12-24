import math.QuarticLimit
import math.QuarticReflection

/-!
# Regulated Schwinger functions from the interacting lattice integral

Use tori with an even number of time slices. A discretization reads each
word on the grid and gives a linear functional on the tests for every
cutoff. On a sewn pair of words the functional approaches the average of
the product of reflected and positive-time measurements. The comparison is
made after integration. The tests do not record at which overall time a
pair is placed, whereas its reading in a single lattice field does.
In the limit the functionals are normalized, Hermitian and reflection
positive. Uniform continuity in the distribution topology remains an
estimate on these functionals.
-/
namespace Theory.QuarticTori
open QuarticLattice QuarticReflection TorusReflection GaussianInteriors
open SchwingerData SchwingerLimit QuarticLimit Filter Topology MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section

def sizes : Filter ℕ := map (fun k : ℕ => 2*k+1) atTop

instance : sizes.NeBot := by unfold sizes; infer_instance

theorem large : sizes ≤ atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop a] with n hn
  omega

theorem even : ∀ᶠ n in sizes, Even ((n+1)*(n+1)) := by
  rw [sizes,eventually_map]
  exact Eventually.of_forall fun n =>
    (show Even (2*n+1+1) from ⟨n+1,by omega⟩).mul_right _

variable {n : ℕ} {m t : ℝ}

def turn (x : Space n) : Space n := WithLp.toLp 2 (fun i => x (flip n i))

theorem symmetric (hm : 0 < m) (g : Space n → ℂ) (hg : Measurable g) :
    (∫ x, g (turn x) ∂law n m) = ∫ x, g x ∂law n m := by
  let X := (grid n m).field
  let Y := fun i => X (flip n i)
  have c (i j : Site n) : cov[X i,X j; law n m] = (precision n m)⁻¹ i j :=
    covariance_eval_multivariateGaussian (QuarticLattice.positive n hm).inv.posSemidef i j
  have h := GaussianInteriors.identical (centered n m) Y X (by
    intro i j; unfold Y; rw [c,c,mirror hm])
  let F := fun x : Site n → ℝ => g (WithLp.toLp 2 x)
  have f : Measurable F := hg.comp (by fun_prop)
  change (∫ x, F (bundle Y x) ∂law n m) = ∫ x, F (bundle X x) ∂law n m
  rw [← integral_map (bundle Y).measurable.aemeasurable f.aestronglyMeasurable,h,
    integral_map (bundle X).measurable.aemeasurable f.aestronglyMeasurable]

theorem action (hm : 0 < m) (x : Space n) :
    (grid n m).action (turn x) = (grid n m).action x := by
  have b : wall (turn x) = wall x := by
    ext1 i
    change x (flip n i.val) = x i.val
    rw [i.property]
  have d : minus (turn x) = plus x := by
    ext1 i
    change x (flip n (flip n i.val)) = x i.val
    rw [twice]
  rw [factor hm,factor hm,b,d,show plus (turn x) = minus x from rfl,add_comm]

def weight (m t : ℝ) (x : Space n) : ℂ := Real.exp (-t * (grid n m).action x)

def Z (n : ℕ) (m t : ℝ) := StableTilt.raw (law n m) (grid n m).action (fun _ => 1) t

theorem weighted (m : ℝ) (ht : 0 ≤ t) {g : Space n → ℂ}
    (h : Integrable g (law n m)) :
    Integrable (fun x => g x * weight m t x) (law n m) := by
  obtain ⟨B,_,hB⟩ := (grid n m).stable.bound
  refine h.mul_bdd (c := Real.exp (t*B)) ?_ ?_
  · have hc := (grid n m).stable.cont
    unfold weight
    fun_prop
  filter_upwards with x
  rw [weight,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (hB x) ht]

/-- The normalized interacting average on the torus. -/
def mean (n : ℕ) (m t : ℝ) (F : Space n → ℂ) : ℂ :=
  (∫ x, F x * weight m t x ∂law n m) / (Z n m t : ℂ)

/-- One packet is read on the reflected half, the other at positive times. -/
def sewn (F G : Test n) (x : Space n) : ℂ := conj (F (wall x,plus x)) * G (wall x,minus x)

theorem mirrored (hm : 0 < m) {F G : (Wall n → ℝ) × (Half n → ℝ) → ℂ}
    (hF : Measurable F) (hG : Measurable G) :
    conj (mean n m t (sewn G F)) = mean n m t (sewn F G) := by
  let a := fun x => sewn F G x * weight m t x
  have hc := (grid n m).stable.cont
  have ha : Measurable a := by
    simp only [a,sewn,weight]
    have u : Continuous (@wall n) := by unfold wall; fun_prop
    have p : Continuous (@plus n) := by unfold plus; fun_prop
    have q : Continuous (@minus n) := by unfold minus; fun_prop
    exact ((Complex.continuous_conj.measurable.comp (hF.comp
      (u.prodMk p).measurable)).mul (hG.comp (u.prodMk q).measurable)).mul
      (by fun_prop)
  have e (x : Space n) : conj (sewn G F x * weight m t x) = a (turn x) := by
    have b : wall (turn x) = wall x := by
      ext1 i
      change x (flip n i.val) = x i.val
      rw [i.property]
    have d : minus (turn x) = plus x := by
      ext1 i
      change x (flip n (flip n i.val)) = x i.val
      rw [twice]
    unfold a weight sewn
    rw [b,d,show plus (turn x) = minus x from rfl,action hm,
      map_mul,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    ring
  change conj ((∫ x, sewn G F x * weight m t x ∂law n m) / (Z n m t : ℂ)) =
    (∫ x, a x ∂law n m) / (Z n m t : ℂ)
  rw [map_div₀,Complex.conj_ofReal,← integral_conj]
  simp_rw [e]
  rw [symmetric hm a ha]

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]

/-- Functionals on the tests, one for each cutoff, that agree with the
lattice averages of sewn words up to an error that tends to zero. -/
structure Readout (D : Data V B P Q) (m t : ℝ) where
  S : ℕ → D.laplace →ₗ[ℂ] ℂ
  packet : ∀ n, D.words → Test n
  measurable : ∀ n f, Measurable (packet n f)
  integrable : ∀ n f g, Integrable (sewn (packet n f) (packet n g)) (law n m)
  empty : Tendsto (fun n => S n (ordered D.empty D.empty)) sizes (𝓝 1)
  sew : ∀ f g, Tendsto (fun n => S n (ordered f g) -
    mean n m t (sewn (packet n f) (packet n g))) sizes (𝓝 0)

namespace Readout
variable {D : Data V B P Q} (R : Readout D m t)

theorem positive (hm : 0 < m) (ht : 0 ≤ t) (f : D.words) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in sizes, -ε ≤ (R.S n (ordered f f)).re := by
  have h := ((Complex.continuous_re.tendsto _).comp (R.sew f f)).eventually
    (lt_mem_nhds (show -ε < Complex.re 0 from neg_lt_zero.mpr he))
  filter_upwards [even,h] with n hn h
  have p : 0 ≤ (mean n m t (sewn (R.packet n f) (R.packet n f))).re := by
    rw [mean,Complex.div_ofReal_re]
    exact reflection hm hn ht _ (R.measurable n f) (R.integrable n f f)
  have q : -ε < (R.S n (ordered f f)).re -
      (mean n m t (sewn (R.packet n f) (R.packet n f))).re := h
  linarith only [p,q]

theorem hermitian (hm : 0 < m) (f g : D.words) :
    Tendsto (fun n => conj (R.S n (ordered g f)) - R.S n (ordered f g)) sizes (𝓝 0) := by
  have h := ((continuous_star.tendsto _).comp (R.sew g f)).sub (R.sew f g)
  rw [star_zero,sub_zero] at h
  refine h.congr fun n => ?_
  change conj (R.S n (ordered g f) - mean n m t (sewn (R.packet n g) (R.packet n f))) - _ = _
  rw [map_sub,mirrored hm (R.measurable n f) (R.measurable n g),sub_sub_sub_cancel_right]

/-- The only analytic bound needed to extract a common cluster point
is an eventual envelope continuous at the zero test. -/
structure Estimate where
  p : D.laplace → ℝ
  small : Tendsto p (𝓝 0) (𝓝 0)
  bound : ∀ b, ∀ᶠ n in sizes, ‖R.S n b‖ ≤ p b

def family (hm : 0 < m) (ht : 0 ≤ t) (a : R.Estimate) : Family sizes D where
  S := R.S
  p := a.p
  small := a.small
  estimate := a.bound
  positive := R.positive hm ht
  hermitian := R.hermitian hm
  normal := R.empty

/-- A test represents a power of the smeared lattice field if the
functional approaches the lattice average of that power. The average
is the normalized moment of the interacting measure. -/
theorem test_moment (hm : 0 < m) (ht : 0 ≤ t) (a : R.Estimate)
    (f : ∀ n, Site n → ℝ) (k : ℕ) (u : D.laplace)
    (hu : Tendsto (fun n => R.S n u -
      mean n m t (fun x => ((probe n m (f n) x ^ k : ℝ) : ℂ))) sizes (𝓝 0)) :
    Matches (R.family hm ht a) m t f k u := by
  refine ((Complex.continuous_re.tendsto _).comp hu).congr fun n => ?_
  change (R.S n u - mean n m t (fun x => ((probe n m (f n) x ^ k : ℝ) : ℂ))).re =
    (R.S n u).re - _
  rw [Complex.sub_re,mean,Complex.div_ofReal_re]
  simp only [weight,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]
  rfl

end Readout

theorem joint :
    Tendsto spacing sizes (𝓝 0) ∧
      Tendsto (fun k => (Fintype.card (Axis k) : ℝ) * spacing k) sizes atTop :=
  ⟨remove_cutoffs.1.mono_left large,remove_cutoffs.2.mono_left large⟩

open SchwingerMass SchwingerTime SchwingerSpectrum GramCompletion
open scoped InnerProductSpace

/-- Apply the spectral and cumulant conclusions to the *same* joint limit. The functionals
approach normalized lattice integrals on sewn words and on the tests two and four. The uniform
estimates and the discretization of the test space are explicit inputs to this criterion. -/
theorem criterion {D : Data V B P Q} [IsUniformAddGroup B] [ContinuousConstSMul ℂ B]
    [IsTopologicalAddGroup V] (R : Readout D m t) (hm : 0 < m) (ht : 0 < t)
    (a : R.Estimate) (L : Regular D) (b : Boundary L)
    {Δ C r : ℝ} (hd : 0 < Δ) (dec : Clustering (R.family hm ht.le a) L Δ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (small : 3*C*r^2*t ≤ 12)
    {f : ∀ n, Site n → ℝ} (hf : ∀ᶠ n in sizes, Plateau (f n))
    (hc : Insertions sizes m t C r f) {two four : D.laplace}
    (h₂ : Tendsto (fun n => R.S n two -
      mean n m t (fun x => ((probe n m (f n) x ^ 2 : ℝ) : ℂ))) sizes (𝓝 0))
    (h₄ : Tendsto (fun n => R.S n four -
      mean n m t (fun x => ((probe n m (f n) x ^ 4 : ℝ) : ℂ))) sizes (𝓝 0)) :
    let A := R.family hm ht.le a
    let M := A.result.space
    (∀ u : D.laplace, Tendsto (fun n => R.S n u) (along sizes) (𝓝 (A.result.W u.val))) ∧
    (A.result.W four.val).re - 3*(A.result.W two.val).re^2 < 0 ∧
    ∃ U : Stone.Flow M.F,
      IsSelfAdjoint (Stone.generator U) ∧
      (∀ x : (Stone.generator U).domain, 0 ≤ (⟪x.val,Stone.generator U x⟫_ℂ).re) ∧
      (∀ s, U.U s (M.j D.empty.val) = M.j D.empty.val) ∧
      (∀ x, (x,0) ∈ (Stone.generator U).graph → ∃ z : ℂ, x = z • M.j D.empty.val) ∧
      (∀ y ∈ Set.Ioo 0 Δ, (y:ℂ) ∉ EuclideanGap.spectrum (Stone.generator U)) ∧
      (∀ u v : V, ∀ s, Tendsto (fun y => correlator (A.regular L) u v y s) (𝓝[>] 0)
        (𝓝 ⟪M.j u,U.U s (M.j v)⟫_ℂ)) := by
  intro A M
  exact ⟨convergence A,QuarticLimit.reconstruct A L M b hd dec hm ht hC hr small hf hc
    (R.test_moment hm ht.le a f 2 two h₂) (R.test_moment hm ht.le a f 4 four h₄)⟩

end
end Theory.QuarticTori
