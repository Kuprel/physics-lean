import FromAxioms.QuarticLimit
import FromAxioms.QuarticReflection

/-!
# Regulated Schwinger functions from the interacting lattice integral

Use tori with an even number of time slices. A discretization specifies
how a test is read on the grid and identifies a sewn word with the
product of reflected and positive-time measurements. The resulting
functionals are linear, normalized, Hermitian and reflection positive.
Uniform continuity in the distribution topology remains an estimate
on these integrals.
-/
namespace FromAxioms.QuarticTori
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

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]

structure Readout (D : Data V B P Q) (m : ℝ) where
  eval : ∀ n, D.laplace →ₗ[ℂ] (Space n → ℂ)
  packet : ∀ n, D.words → Test n
  measurable : ∀ n f, Measurable (packet n f)
  integrable : ∀ n b, Integrable (eval n b) (law n m)
  empty : ∀ᶠ n in sizes, ∀ x, eval n (ordered D.empty D.empty) x = 1
  sew : ∀ f g, ∀ᶠ n in sizes, ∀ x, eval n (ordered f g) x =
    conj (packet n f (wall x,plus x)) * packet n g (wall x,minus x)

namespace Readout
variable {D : Data V B P Q} (R : Readout D m)

def S (ht : 0 ≤ t) (n : ℕ) : D.laplace →ₗ[ℂ] ℂ where
  toFun b := (∫ x, R.eval n b x * weight m t x ∂law n m) / (Z n m t : ℂ)
  map_add' a b := by
    simp only [map_add,Pi.add_apply,add_mul]
    rw [integral_add (weighted m ht (R.integrable n a)) (weighted m ht (R.integrable n b)),add_div]
  map_smul' a b := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]
    rw [integral_const_mul,mul_div_assoc]

theorem normalized (ht : 0 ≤ t) :
    ∀ᶠ n in sizes, R.S ht n (ordered D.empty D.empty) = 1 := by
  filter_upwards [R.empty] with n hn
  have a : 0 < Z n m t := (grid n m).stable.partition ht
  have nz : (Z n m t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne'
  change _ / (Z n m t : ℂ) = 1
  apply (div_eq_one_iff_eq nz).mpr
  simp only [hn,one_mul,weight,integral_complex_ofReal,Z,StableTilt.raw]

theorem positive (hm : 0 < m) (ht : 0 ≤ t) (f : D.words) :
    ∀ᶠ n in sizes, 0 ≤ (R.S ht n (ordered f f)).re := by
  filter_upwards [even,R.sew f f] with n hn h
  have e : R.eval n (ordered f f) = insertion (R.packet n f) := funext h
  have hi := R.integrable n (ordered f f)
  rw [e] at hi
  change 0 ≤ ((∫ x, R.eval n (ordered f f) x * weight m t x ∂law n m) / (Z n m t : ℂ)).re
  rw [e,Complex.div_ofReal_re]
  exact reflection hm hn ht _ (R.measurable n f) hi

theorem hermitian (hm : 0 < m) (ht : 0 ≤ t) (f g : D.words) :
    ∀ᶠ n in sizes, conj (R.S ht n (ordered g f)) = R.S ht n (ordered f g) := by
  filter_upwards [R.sew f g,R.sew g f] with n hf hg
  let a := fun x => R.eval n (ordered f g) x * weight m t x
  have hc := (grid n m).stable.cont
  have ha : Measurable a := by
    simp only [a,hf,weight]
    have u : Continuous (@wall n) := by unfold wall; fun_prop
    have p : Continuous (@plus n) := by unfold plus; fun_prop
    have q : Continuous (@minus n) := by unfold minus; fun_prop
    exact ((Complex.continuous_conj.measurable.comp ((R.measurable n f).comp
      (u.prodMk p).measurable)).mul ((R.measurable n g).comp (u.prodMk q).measurable)).mul
      (by fun_prop)
  have e (x : Space n) :
      conj (R.eval n (ordered g f) x * weight m t x) = a (turn x) := by
    have b : wall (turn x) = wall x := by
      ext1 i
      change x (flip n i.val) = x i.val
      rw [i.property]
    have d : minus (turn x) = plus x := by
      ext1 i
      change x (flip n (flip n i.val)) = x i.val
      rw [twice]
    unfold a weight
    rw [hg,hf,b,d,show plus (turn x) = minus x from rfl,action hm,
      map_mul,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    ring
  change conj ((∫ x, R.eval n (ordered g f) x * weight m t x ∂law n m) /
    (Z n m t : ℂ)) = (∫ x, a x ∂law n m) / (Z n m t : ℂ)
  rw [map_div₀,Complex.conj_ofReal,← integral_conj]
  simp_rw [e]
  rw [symmetric hm a ha]

/-- The only analytic bound needed to extract a common cluster point
is an eventual envelope continuous at the zero test. -/
structure Estimate (ht : 0 ≤ t) where
  p : D.laplace → ℝ
  small : Tendsto p (𝓝 0) (𝓝 0)
  bound : ∀ b, ∀ᶠ n in sizes, ‖R.S ht n b‖ ≤ p b

def family (hm : 0 < m) (ht : 0 ≤ t) (a : R.Estimate ht) : Family sizes D where
  S := R.S ht
  p := a.p
  small := a.small
  estimate := a.bound
  positive := R.positive hm ht
  hermitian := R.hermitian hm ht
  normal := R.normalized ht

/-- Read a test representing an actual power of the smeared lattice field.
The agreement of its moments with the test functional is a consequence
of the normalization, including the free Gaussian partition function. -/
theorem test_moment (hm : 0 < m) (ht : 0 ≤ t) (a : R.Estimate ht)
    (f : ∀ n, Site n → ℝ) (k : ℕ) (u : D.laplace)
    (hu : ∀ᶠ n in sizes, ∀ x, R.eval n u x = ((probe n m (f n) x ^ k : ℝ) : ℂ)) :
    Matches (R.family hm ht a) m t f k u := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hu] with n hn
  change 0 = ((∫ x, R.eval n u x * weight m t x ∂law n m) /
    (Z n m t : ℂ)).re - _
  rw [eq_sub_iff_add_eq,zero_add,Complex.div_ofReal_re]
  simp only [hn,weight,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]
  rfl

end Readout

theorem joint :
    Tendsto spacing sizes (𝓝 0) ∧
      Tendsto (fun k => (Fintype.card (Axis k) : ℝ) * spacing k) sizes atTop :=
  ⟨remove_cutoffs.1.mono_left large,remove_cutoffs.2.mono_left large⟩

open SchwingerMass SchwingerTime SchwingerSpectrum GramCompletion
open scoped InnerProductSpace

/-- Apply the spectral and cumulant conclusions to the *same* joint
limit of normalized lattice integrals. The uniform estimates and the
discretization of the test space are explicit inputs to this criterion. -/
theorem criterion {D : Data V B P Q} [IsUniformAddGroup B] [ContinuousConstSMul ℂ B]
    [IsTopologicalAddGroup V] (R : Readout D m) (hm : 0 < m) (ht : 0 < t)
    (a : R.Estimate ht.le) (L : Regular D) (b : Boundary L)
    {Δ C r : ℝ} (hd : 0 < Δ) (dec : Clustering (R.family hm ht.le a) L Δ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (small : 3*C*r^2*t ≤ 12)
    {f : ∀ n, Site n → ℝ} (hf : ∀ᶠ n in sizes, Plateau (f n))
    (hc : Insertions sizes m t C r f) {two four : D.laplace}
    (h₂ : ∀ᶠ n in sizes, ∀ x, R.eval n two x = ((probe n m (f n) x ^ 2 : ℝ) : ℂ))
    (h₄ : ∀ᶠ n in sizes, ∀ x, R.eval n four x = ((probe n m (f n) x ^ 4 : ℝ) : ℂ)) :
    let A := R.family hm ht.le a
    let M := A.result.space
    (∀ u : D.laplace, Tendsto (fun n => R.S ht.le n u) (along sizes) (𝓝 (A.result.W u.val))) ∧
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
end FromAxioms.QuarticTori
