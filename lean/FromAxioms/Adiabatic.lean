import FromAxioms.BandInverse
import FromAxioms.DysonFlow

/-!
# Adiabatic transport and leakage

Let s be the slow time and R the total run time, in units with ℏ = 1.
The propagator solves U' = −i R H U. Subtract i R times the transported
projection from the transported commutator solution. Its derivative
contains only the bounded derivative of that solution.
-/
namespace FromAxioms.Adiabatic
noncomputable section
open Filter Topology Set
variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
  {H P X : ℝ → A}

omit [Nontrivial A] in
theorem spectral {H P : A} (hh : IsSelfAdjoint H) (hp : P*P = P)
    (h : ∃ f : ℂ → ℂ, P = cfc f H) : Band H P := by
  have he (x : A) (hx : H*x = x*H) : P*x = x*P := by
    obtain ⟨f,hf⟩ := h
    rw [hf]
    exact Commute.cfc (show Commute H x from hx) (by rw [hh.star_eq]; exact hx) f
  exact ⟨hp,(he H rfl).symm,he⟩

def freq (R : ℝ) : ℂ := Complex.I * R

def evolution (H : ℝ → A) (R : ℝ) := Dyson.U (fun t => -freq R • H t) 0

def transport (H X : ℝ → A) (R s : ℝ) :=
  star (evolution H R s) * X s * evolution H R s

omit [Nontrivial A] in
theorem skew (hh : ∀ s, IsSelfAdjoint (H s)) (R s : ℝ) :
    star (-freq R • H s) = -(-freq R • H s) := by
  simp [freq,(hh s).star_eq]

theorem unitary_evolution (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) (R t : ℝ) :
    evolution H R t ∈ unitary A :=
  Dyson.is_unitary (continuous_const.smul hc) (skew hh R) _ _

theorem evolve_zero (hc : Continuous H) (R : ℝ) : evolution H R 0 = 1 :=
  Dyson.initial _ (continuous_const.smul hc)

theorem transported_norm (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) (R t : ℝ) :
    ‖transport H X R t‖ ≤ ‖X t‖ := by
  have he := CStarRing.norm_of_mem_unitary (unitary_evolution hc hh R t)
  unfold transport
  apply (norm_mul_le _ _).trans
  rw [he,mul_one]
  apply (norm_mul_le _ _).trans
  rw [norm_star,he,one_mul]

theorem transport_rate (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (R s : ℝ) {d : A} (hd : HasDerivAt X d s) :
    HasDerivAt (transport H X R)
      (star (evolution H R s) * (d + freq R • (H s * X s - X s * H s)) * evolution H R s) s := by
  have du : HasDerivAt (evolution H R) ((-freq R • H s) * evolution H R s) s :=
    Dyson.rate _ (continuous_const.smul hc) _
  apply ((du.star.mul hd).mul du).congr_deriv
  rw [star_mul,skew hh]
  simp only [Pi.mul_apply,neg_smul,neg_neg,add_mul,mul_add,sub_mul,mul_sub,
    smul_sub,smul_mul_assoc,mul_smul_comm,neg_mul,mul_neg,mul_assoc]
  abel


def correction (H P X : ℝ → A) (R s : ℝ) :=
  transport H X R s - freq R • transport H P R s

theorem correction_rate (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (hp : Differentiable ℝ P) (hx : Differentiable ℝ X)
    (comm : ∀ t, H t * P t = P t * H t) (eq : ∀ t, H t * X t - X t * H t = deriv P t)
    (R s : ℝ) : HasDerivAt (correction H P X R) (transport H (deriv X) R s) s := by
  have dp := transport_rate hc hh R s (hp s).hasDerivAt
  have dx := transport_rate hc hh R s (hx s).hasDerivAt
  rw [comm,sub_self,smul_zero,add_zero] at dp
  rw [eq] at dx
  apply (dx.sub (dp.const_smul (freq R))).congr_deriv
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,add_sub_cancel_right]
  rfl

theorem bound (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (hp : Differentiable ℝ P) (hx : Differentiable ℝ X)
    (comm : ∀ t, H t * P t = P t * H t) (eq : ∀ t, H t * X t - X t * H t = deriv P t)
    {B C : ℝ} (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖X t‖ ≤ B)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv X t‖ ≤ C)
    {R t : ℝ} (hr : 0 < R) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖transport H P R t - P 0‖ ≤ (2*B+C) / R := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := C) (f' := transport H (deriv X) R)
    (fun s _ => (correction_rate hc hh hp hx comm eq R s).hasDerivWithinAt)
    (fun s hs => (transported_norm hc hh _ _).trans (hd s hs)) hz ht
  have hs : C * ‖t - 0‖ ≤ C := by
    rw [sub_zero,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_right ((norm_nonneg _).trans (hd 0 hz)) ht.2
  have h₁ : ‖transport H X R t - X 0‖ ≤ B+B :=
    (norm_sub_le _ _).trans (add_le_add ((transported_norm hc hh R t).trans (hb t ht)) (hb 0 hz))
  have h₂ : freq R • (transport H P R t - P 0) = transport H X R t - X 0 -
      (correction H P X R t - correction H P X R 0) := by
    simp only [correction,transport,smul_sub,evolve_zero hc,star_one,one_mul,mul_one]
    abel
  have hu := (norm_sub_le (transport H X R t - X 0) (correction H P X R t -
    correction H P X R 0)).trans (add_le_add h₁ (he.trans hs))
  rw [← h₂,norm_smul,freq,norm_mul,Complex.norm_I,Complex.norm_real,one_mul,
    Real.norm_of_nonneg hr.le] at hu
  rw [le_div_iff₀ hr,mul_comm,two_mul]
  exact hu


def leakage (H P : ℝ → A) (R t : ℝ) :=
  (1-P t) * evolution H R t * P 0

theorem leak_le (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (h₀ : P 0 * P 0 = P 0) (R t : ℝ) :
    ‖leakage H P R t‖ ≤ ‖transport H P R t - P 0‖ * ‖P 0‖ := by
  have hu := unitary_evolution hc hh R t
  have he : leakage H P R t =
      evolution H R t * (P 0 - transport H P R t) * P 0 := by
    unfold leakage transport
    rw [sub_mul,one_mul,mul_sub,mul_assoc _ _ (evolution H R t),
      ← mul_assoc (evolution H R t) (star _), (Unitary.mem_iff.mp hu).2,one_mul]
    simp only [sub_mul,mul_assoc,h₀]
  rw [he,norm_sub_rev]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans_eq (by rw [CStarRing.norm_of_mem_unitary hu,one_mul])

variable [FiniteDimensional ℝ A]

theorem inverse_time (h : ContDiff ℝ 2 H) (hh : ∀ s, IsSelfAdjoint (H s))
    (hp : Continuous P) (hb : ∀ s, Band (H s) (P s)) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ t ∈ Icc (0:ℝ) 1, ‖leakage H P R t‖ ≤ C/R := by
  have hx := solution_smooth h hp hb
  have hd : Continuous (deriv (solution H P)) :=
    (show ContDiff ℝ 0 (deriv (solution H P)) from hx.deriv').continuous
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hx.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨(2*B+D)*‖P 0‖,fun R hr t ht => ?_⟩
  have he := bound h.continuous hh ((smooth h hp hb).differentiable (by decide))
    (hx.differentiable (by decide)) (fun s => (hb s).comm) (solution_comm h hp hb) hB hD hr ht
  rw [mul_div_right_comm]
  exact (leak_le h.continuous hh (hb 0).idem R t).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))


/-- A continuous spectral projection selects whole eigenspaces of the
finite-dimensional Hamiltonian, allowing any degeneracies within the
band. The estimate is uniform over the entire slow-time interval. -/
theorem adiabatic (h : ContDiff ℝ 2 H) (hh : ∀ s, IsSelfAdjoint (H s))
    (hp : Continuous P) (proj : ∀ s, P s * P s = P s)
    (band : ∀ s, ∃ f : ℂ → ℂ, P s = cfc f (H s)) :
    (∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ t ∈ Icc (0:ℝ) 1, ‖leakage H P R t‖ ≤ C/R) ∧
    TendstoUniformlyOn (leakage H P) (fun _ => 0) atTop (Icc 0 1) := by
  obtain ⟨C,hC⟩ := inverse_time h hh hp (fun s => spectral (hh s) (proj s) (band s))
  refine ⟨⟨C,hC⟩, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have ht : Tendsto (fun R : ℝ => C/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hε)] with R hr he
  intro t ht'
  rw [dist_zero_left]
  exact (hC R hr t ht').trans_lt he


end
end FromAxioms.Adiabatic
