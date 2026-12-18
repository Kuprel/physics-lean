import math.SchrodingerMath
import math.Stone

/-!
# The initial value problem on a complex Hilbert space

First prove uniqueness and conservation for any pair of differentiable
curves whose instantaneous generators satisfy the symmetry identity.
Then construct solutions for bounded self-adjoint operators and for the
possibly unbounded generator of a strongly continuous unitary group.
-/
namespace Theory.SchrodingerMath
noncomputable section
open Complex
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The product rule cancels the two rates. This calculation also works
when the common symmetric operator depends on the parameter. -/
theorem overlap {ψ φ a b : ℝ → E}
    (hψ : ∀ t, HasDerivAt ψ (-I • a t) t)
    (hφ : ∀ t, HasDerivAt φ (-I • b t) t)
    (hs : ∀ t, ⟪a t, φ t⟫_ℂ = ⟪ψ t, b t⟫_ℂ) (t s : ℝ) :
    ⟪ψ t, φ t⟫_ℂ = ⟪ψ s, φ s⟫_ℂ := by
  have hd (u : ℝ) : HasDerivAt (fun v => ⟪ψ v, φ v⟫_ℂ) 0 u := by
    refine ((hψ u).inner ℂ (hφ u)).congr_deriv ?_
    simp only [inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg,hs,
      neg_mul,neg_add_cancel]
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s

private theorem same {ψ a : ℝ → E} (hψ : ∀ t, HasDerivAt ψ (-I • a t) t)
    (hs : ∀ t, ⟪a t, ψ t⟫_ℂ = ⟪ψ t, a t⟫_ℂ) (init : ψ 0 = 0) (t : ℝ) :
    ψ t = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [overlap hψ hψ hs t 0,init,inner_zero_right]

/-- Uniqueness does not require the existence of a propagator or
continuity of the family of operators. -/
theorem time_dependent_unique (H : ℝ → E →ₗ[ℂ] E)
    (symm : ∀ t, (H t).IsSymmetric) {ψ φ : ℝ → E}
    (hψ : ∀ t, HasDerivAt ψ (-I • H t (ψ t)) t)
    (hφ : ∀ t, HasDerivAt φ (-I • H t (φ t)) t) (initial : ψ 0 = φ 0) :
    ψ = φ := by
  have h (t : ℝ) : HasDerivAt (ψ - φ) (-I • H t ((ψ - φ) t)) t := by
    rw [Pi.sub_apply,map_sub,smul_sub]
    exact (hψ t).sub (hφ t)
  ext t
  exact sub_eq_zero.mp (same h (fun u => symm u _ _) (sub_eq_zero.mpr initial) t)

variable [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

theorem orbit_derivative {U : ℝ → Op} {H : Op} (h : Solves H U) (x : E) (t : ℝ) :
    HasDerivAt (fun s => U s x) (-I • H (U t x)) t := by
  let L := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  have d := L.hasFDerivAt.comp_hasDerivAt t (h.2 t)
  change HasDerivAt (fun s => U s x) ((-(I • H) * U t) x) t at d
  simpa only [mul_apply_eq_comp, neg_apply,
    smul_apply,neg_smul] using d

/-- The vector equation in the conventional order, with a unique
self-adjoint generator for the entire group. -/
theorem vector_equation {U : ℝ → Op} (h : GroupCurve U) :
    ∃! H : Op, star H = H ∧ ∀ (x : E) (t : ℝ),
      DifferentiableAt ℝ (fun s => U s x) t ∧
      I • deriv (fun s => U s x) t = H (U t x) := by
  obtain ⟨H,⟨hh,sol⟩,_⟩ := (schrodinger U).mp h
  have he (x : E) (t : ℝ) : I • deriv (fun s => U s x) t = H (U t x) := by
    rw [(orbit_derivative sol x t).deriv,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]
  refine ⟨H,⟨hh,fun x t => ⟨(orbit_derivative sol x t).differentiableAt,he x t⟩⟩,?_⟩
  intro K hk
  ext x
  have eq := (hk.2 x 0).2.symm.trans (he x 0)
  rwa [h.zero,one_apply_eq_self] at eq

/-- For bounded self-adjoint operators the solution exists for every
initial vector, on the entire real line. -/
theorem initial_value (H : Op) (hh : star H = H) (x : E) :
    ∃! ψ : ℝ → E, ψ 0 = x ∧ ∀ t, HasDerivAt ψ (-I • H (ψ t)) t := by
  let ψ := fun t => propagator H t x
  have d (t : ℝ) : HasDerivAt ψ (-I • H (ψ t)) t := orbit_derivative (solves_exp H) x t
  have z : ψ 0 = x := by simp [ψ,(solves_exp H).1]
  have symm : H.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪H v,w⟫_ℂ = ⟪v,H w⟫_ℂ
    have e := ContinuousLinearMap.adjoint_inner_left H w v
    rwa [← ContinuousLinearMap.star_eq_adjoint,hh] at e
  exact ⟨ψ,⟨z,d⟩,fun φ k => time_dependent_unique (fun _ => H.toLinearMap)
    (fun _ => symm) k.2 d (k.1.trans z.symm)⟩

/-- A strong solution stays inside the specified domain. Its derivative
is taken in the ambient Hilbert space. -/
def Strong (A : E →ₗ.[ℂ] E) (ψ : ℝ → A.domain) : Prop :=
  ∀ t, HasDerivAt (fun s => (ψ s).val) (-I • A (ψ t)) t

omit [CompleteSpace E] in
theorem strong_unique {A : E →ₗ.[ℂ] E} (hs : A.IsFormalAdjoint A)
    {ψ φ : ℝ → A.domain} (hp : Strong A ψ) (hq : Strong A φ) (hz : ψ 0 = φ 0) :
    ψ = φ := by
  have h (t : ℝ) : HasDerivAt (fun s => (ψ s).val - (φ s).val)
      (-I • A (ψ t - φ t)) t := by
    rw [A.map_sub,smul_sub]
    exact (hp t).sub (hq t)
  funext t
  exact Subtype.ext (sub_eq_zero.mp (same h (fun u => hs (ψ u - φ u) (ψ u - φ u)) (by rw [hz,sub_self]) t))

/-- The possibly unbounded case. Every initial vector in the dense
generator domain has exactly one strong solution. The orbit of a
vector outside that domain is nowhere differentiable. -/
theorem strong_initial_value (F : Stone.Flow E) :
    IsSelfAdjoint (Stone.generator F) ∧ Dense ((Stone.generator F).domain : Set E) ∧
    (∀ x : (Stone.generator F).domain,
      ∃! ψ : ℝ → (Stone.generator F).domain, ψ 0 = x ∧ Strong (Stone.generator F) ψ) ∧
    ∀ x ∉ (Stone.generator F).domain, ∀ t, ¬ DifferentiableAt ℝ (fun s => F.U s x) t := by
  refine ⟨Stone.self_adjoint F,Stone.dense F,fun x => ?_,
    fun x hx t hd => hx ((Stone.domain_iff F x t).mpr hd)⟩
  let ψ (t : ℝ) : (Stone.generator F).domain := ⟨F.U t x.val,Stone.invariant F x t⟩
  have hz : ψ 0 = x := Subtype.ext (F.zero _)
  have h : Strong (Stone.generator F) ψ := by
    intro t
    unfold ψ
    rw [Stone.commute]
    exact Stone.schrodinger F x t
  exact ⟨ψ,⟨hz,h⟩,fun φ k => strong_unique (Stone.symmetric F) k.2 h (k.1.trans hz.symm)⟩

end
end Theory.SchrodingerMath
