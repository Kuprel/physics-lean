import math.AdSBasis
import math.DiagonalEnergy

/-!
# Positive self-adjoint dynamics and finite-energy solutions

In the Jacobi Hilbert basis the maximal diagonal operator extends the
radial differential expression on every twice differentiable regular
profile. For waves, conservation holds on precisely the finite-energy
data, without differentiating an infinite mode sum.
-/
namespace Theory.AdSNormal
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {a b : ℝ} (hb : 0 < b) (ha : 0 < a)

def eigen (b a : ℝ) (n : ℕ) := freq b a n ^ 2
def spatial (b a : ℝ) := DiagonalEnergy.energy (eigen b a)

theorem stable (b a : ℝ) :
    IsSelfAdjoint (spatial b a) ∧
      ∀ f : (spatial b a).domain, 0 ≤ (⟪f.val,spatial b a f⟫_ℂ).re := by
  refine ⟨DiagonalEnergy.self_adjoint _,fun f => ?_⟩
  rw [lp.inner_eq_tsum,Complex.re_tsum (lp.summable_inner _ _)]
  refine tsum_nonneg fun n => ?_
  change 0 ≤ (⟪f.val n,(eigen b a n:ℂ) * f.val n⟫_ℂ).re
  rw [RCLike.inner_apply,mul_assoc,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re,eigen]
  exact mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)

def half {u : ℝ → ℝ} (hu : Continuous u) : radialSpace :=
  (half_mem hb ha hu).toLp _

theorem paired {u : ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    ⟪vector hb ha n,half hb ha hu⟫_ℂ =
      ↑(∫ x in Ioo (0:ℝ) 1, weight b a x * (poly b a n x * u x)) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,vector_ae hb ha n,
    (half_mem hb ha hu).coeFn_toLp] with x hx hn hv
  unfold half
  rw [hn,hv,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,← root_sq _ _ hx]
  congr 1
  ring

theorem coefficient_action {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (n : ℕ) :
    (basis hb ha).repr (half hb ha (jacobi_cont b a hu)) n =
      (eigen b a n : ℂ) * (basis hb ha).repr (half hb ha hu.continuous) n := by
  have hs : form b a (poly b a n) u = form b a u (poly b a n) := by
    ext
    unfold form
    ring
  have h : (∫ x in Ioo (0:ℝ) 1, weight b a x * (poly b a n x * jacobi b a u x)) =
      eigen b a n * (∫ x in Ioo (0:ℝ) 1, weight b a x * (poly b a n x * u x)) := by
    rw [green hb ha (poly_smooth _ _ _) hu,hs,← green hb ha hu (poly_smooth _ _ _),
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    simp only [poly_eigen hb,eigen]
    ring
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,basis_eq,unitVector,
    inner_smul_left,inner_smul_left,paired,paired,h,Complex.ofReal_mul]
  ring

theorem extends_radial {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ∃ f : (spatial b a).domain,
      f.val = (basis hb ha).repr (half hb ha hu.continuous) ∧
      spatial b a f = (basis hb ha).repr (half hb ha (jacobi_cont b a hu)) := by
  let v := (basis hb ha).repr (half hb ha hu.continuous)
  let w := (basis hb ha).repr (half hb ha (jacobi_cont b a hu))
  have he : (fun n => (eigen b a n:ℂ) * v n) = ⇑w :=
    funext fun n => (coefficient_action hb ha hu n).symm
  have hm : v ∈ (spatial b a).domain := by
    change Memℓp (fun n => (eigen b a n:ℂ) * v n) 2
    rw [he]
    exact (lp.memℓp w)
  exact ⟨⟨v,hm⟩,rfl,lp.ext he⟩

open AdSScalar in
theorem standard (d l μ : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (hBF : -(d^2)/4 ≤ μ) :
    let Δ := upper d μ
    Δ*(Δ-d) = μ ∧ 0 < left d Δ ∧ 0 < right d l ∧
      ∀ u, ContDiff ℝ 2 u →
        0 ≤ ∫ x in Ioo (0:ℝ) 1, weight (left d Δ) (right d l) x *
          (u x * jacobi (left d Δ) (right d l) u x) := by
  let Δ := upper d μ
  have h₁ : 0 < left d Δ := by
    unfold left Δ upper
    linarith [Real.sqrt_nonneg (d^2/4+μ)]
  have h₂ : 0 < right d l := by unfold right; linarith
  refine ⟨(dimension_roots d μ _ hBF).mpr (Or.inr rfl),h₁,h₂,fun u hu => ?_⟩
  refine le_trans (mul_nonneg (sq_nonneg _) ?_) (energy_bound h₁ h₂ hu)
  exact setIntegral_nonneg measurableSet_Ioo fun x hx =>
    mul_nonneg (weight_pos _ _ hx).le (sq_nonneg _)

section
variable {J : Type*} {ω : J → ℝ} {q p : J → ℝ → ℂ}

def Oscillates (ω : J → ℝ) (q p : J → ℝ → ℂ) :=
  ∀ i t, HasDerivAt (q i) (p i t) t ∧ HasDerivAt (p i) ((-ω i ^ 2) • q i t) t

def contribution (ω : J → ℝ) (q p : J → ℝ → ℂ) (t : ℝ) (i : J) :=
  (‖p i t‖^2 + ω i ^ 2 * ‖q i t‖^2) / 2

theorem constant_mode_energy (h : Oscillates ω q p) (i : J) (t : ℝ) :
    contribution ω q p t i = contribution ω q p 0 i := by
  have hd (s : ℝ) : HasDerivAt (fun r => contribution ω q p r i) 0 s := by
    obtain ⟨hq,hp⟩ := h i s
    apply ((hp.norm_sq.fun_add (hq.norm_sq.const_mul (ω i ^ 2))).div_const 2).congr_deriv
    rw [real_inner_smul_right,real_inner_comm (q i s)]
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

theorem conserved (h : Oscillates ω q p) (h₀ : Summable (contribution ω q p 0)) (t : ℝ) :
    HasSum (contribution ω q p t) (∑' i, contribution ω q p 0 i) ∧
      0 ≤ ∑' i, contribution ω q p t i := by
  have e : contribution ω q p t = contribution ω q p 0 :=
    funext fun i => constant_mode_energy h i t
  rw [e]
  exact ⟨h₀.hasSum, tsum_nonneg fun i => by unfold contribution; positivity⟩
end
end
end Theory.AdSNormal
