import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The degree bound from two holomorphic charts

A section is represented by an entire function in one affine chart.
Its expression in the inverse chart has to extend across zero.
No polynomial assumption is made. Subtracting the constant term
and dividing by the coordinate reduces the transition exponent by
one. The base case follows from Liouville's theorem.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Complex Filter Topology Set

def RegularAtPole (N : ℕ) (f : ℂ → ℂ) :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ w : ℂ, w ≠ 0 → g w = w^N * f w⁻¹

def Section (N : ℕ) (f : ℂ → ℂ) := Differentiable ℂ f ∧ RegularAtPole N f

variable {N : ℕ} {f : ℂ → ℂ}

theorem Section.constant (h : Section 0 f) (z : ℂ) : f z = f 0 := by
  obtain ⟨g,hg,e⟩ := h.2
  have d : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have t : Tendsto f (cocompact ℂ) (𝓝 (g 0)) := by
    refine ((hg.continuous.tendsto 0).comp d).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with w hw
    have b : w ≠ 0 := hw
    simp [e _ (inv_ne_zero b)]
  rw [h.1.eq_const_of_tendsto_cocompact t]
  rfl

theorem Section.remove (h : Section (N+1) f) : Section N (dslope f 0) := by
  obtain ⟨g,hg,e⟩ := h.2
  constructor
  · rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr h.1.differentiableOn
  refine ⟨fun z => g z - z^(N+1) * f 0,by fun_prop,?_⟩
  intro w hw
  dsimp only
  rw [e w hw,dslope_of_ne _ (inv_ne_zero hw),slope_def_field,sub_zero,div_inv_eq_mul,pow_succ]
  ring

theorem Section.build (a : ℂ) (h : Section N f) :
    Section (N+1) (fun z => a + z * f z) := by
  obtain ⟨hd,g,hg,e⟩ := h
  refine ⟨by fun_prop,fun w => w^(N+1) * a + g w,by fun_prop,?_⟩
  intro w hw
  dsimp only
  rw [e w hw,pow_succ]
  field_simp

theorem constant_section (N : ℕ) (a : ℂ) : Section N (fun _ => a) :=
  ⟨differentiable_const _,fun w => w^N * a,by fun_prop,fun _ _ => rfl⟩

def express (a : Fin (N+1) → ℂ) (z : ℂ) := ∑ j, a j * z^j.val

theorem express_zero (a : Fin 1 → ℂ) (z : ℂ) : express a z = a 0 := by simp [express]

theorem express_succ (a : Fin (N+2) → ℂ) (z : ℂ) :
    express a z = a 0 + z * express (fun i => a i.succ) z := by
  rw [express,Fin.sum_univ_succ,express,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem holomorphic (a : Fin (N+1) → ℂ) : Section N (express a) := by
  induction N with
  | zero =>
    rw [show express a = fun _ => a 0 from funext (express_zero a)]
    exact constant_section _ _
  | succ n ih =>
    rw [show express a = _ from funext (express_succ a)]
    exact Section.build _ (ih _)

theorem Section.expansion (h : Section N f) : ∃ a : Fin (N+1) → ℂ, express a = f := by
  induction N generalizing f with
  | zero =>
    refine ⟨fun _ => f 0,funext fun z => ?_⟩
    exact (express_zero _ z).trans (h.constant z).symm
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih h.remove
    refine ⟨Fin.cons (f 0) a,funext fun z => ?_⟩
    rw [express_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,ha]
    have q := sub_smul_dslope f 0 z
    rw [sub_zero,smul_eq_mul] at q
    rw [q,add_sub_cancel]

end
end Theory.Giant
