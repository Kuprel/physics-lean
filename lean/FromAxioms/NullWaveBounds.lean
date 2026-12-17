import FromAxioms.NullModeBounds

/-!
# Bounds uniform in the transverse position

Control each summand by a square integrable function of position
times an integrable function of affine distance with finite first
moment. Finite linear combinations retain these properties.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Core

structure Bounds (F G : ℂ → ℝ → ℂ) : Prop where
  first : Continuous (fun p : ℂ × ℝ => F p.1 p.2)
  second : Continuous (fun p : ℂ × ℝ => G p.1 p.2)
  bound : ∃ A : ℂ → ℝ, ∃ B : ℝ → ℝ, MemLp A 2 volume ∧ Integrable B ∧
    Integrable (fun u => ‖u‖ * B u) ∧ (∀ z, 0 ≤ A z) ∧ (∀ u, 0 ≤ B u) ∧
    (∀ z u, ‖F z u‖ ≤ A z) ∧ (∀ z u, ‖G z u‖ ≤ A z) ∧
    (∀ z u, ‖G z u‖ ≤ A z * B u)

variable {F G P Q : ℂ → ℝ → ℂ}

theorem Bounds.add (h : Bounds F G) (k : Bounds P Q) :
    Bounds (fun z u => F z u + P z u) (fun z u => G z u + Q z u) := by
  obtain ⟨A,B,i,j,l,a,b,f,g,t⟩ := h.bound
  obtain ⟨C,D,i',j',l',c,d,p,q,s⟩ := k.bound
  refine ⟨h.first.add k.first,h.second.add k.second,A+C,B+D,i.add i',j.add j',?_,
    fun z => add_nonneg (a z) (c z),fun u => add_nonneg (b u) (d u),
    fun z u => (norm_add_le _ _).trans (add_le_add (f z u) (p z u)),
    fun z u => (norm_add_le _ _).trans (add_le_add (g z u) (q z u)),?_⟩
  · simp only [Pi.add_apply,mul_add]
    exact l.add l'
  intro z u
  apply ((norm_add_le _ _).trans (add_le_add (t z u) (s z u))).trans
  rw [Pi.add_apply,Pi.add_apply,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (d u)) (a z))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (b u)) (c z))

theorem Bounds.scale (h : Bounds F G) (c : ℂ) :
    Bounds (fun z u => c * F z u) (fun z u => c * G z u) := by
  obtain ⟨A,B,i,j,l,a,b,f,g,t⟩ := h.bound
  refine ⟨continuous_const.mul h.first,continuous_const.mul h.second,fun z => ‖c‖*A z,
    B,i.const_mul _,j,l,fun z => mul_nonneg (norm_nonneg _) (a z),b,?_,?_,?_⟩
  · intro z u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f z u) (norm_nonneg _)
  · intro z u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (g z u) (norm_nonneg _)
  intro z u
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t z u) (norm_nonneg _)

def profile (v : Core) (ℏ : ℝ) (z : ℂ) := (v.line (z.re,z.im)).potential ℏ
def current (v : Core) (ℏ : ℝ) (z : ℂ) := (v.line (z.re,z.im)).current ℏ

theorem simple_bounds (v : Mode) (g : Sheet) (ℏ : ℝ) :
    Bounds ((simple v g).profile ℏ) ((simple v g).current ℏ) := by
  obtain ⟨L,hL,h,k⟩ := v.uniform ℏ
  let a := fun z : ℂ => g (z.re,z.im)
  have ca : Continuous a := g.continuous.comp (continuous_re.prodMk continuous_im)
  have ia : MemLp a 2 volume :=
    (g.memLp 2 volume).comp_measurePreserving volume_preserving_equiv_real_prod
  have cv : Continuous (v.potential ℏ) :=
    continuous_iff_continuousAt.mpr fun u => (v.potential_deriv ℏ u).continuousAt
  have e : (simple v g).profile ℏ = fun z u => a z * v.potential ℏ u :=
    funext fun _ => funext fun _ => Mode.potential_times _ _ _ _
  have d : (simple v g).current ℏ = fun z u => a z * v.current ℏ u :=
    funext fun _ => funext fun _ => Mode.current_times _ _ _ _
  rw [e,d]
  refine ⟨(ca.comp continuous_fst).mul (cv.comp continuous_snd),
    (ca.comp continuous_fst).mul ((v.current_cont ℏ).comp continuous_snd),
    fun z => ‖a z‖*L,fun u => ‖v.current ℏ u‖,ia.norm.mul_const _,
    (v.current_integrable ℏ).norm,v.current_first ℏ,
    fun z => mul_nonneg (norm_nonneg _) (zero_le_one.trans hL),fun _ => norm_nonneg _,?_,?_,?_⟩
  · intro z u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)
  · intro z u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (k u) (norm_nonneg _)
  intro z u
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hL) (norm_nonneg _)

end Core

end
end FromAxioms.NullStress
