import math.HyperbolicJets

/-!
# Centred spatial differences for a symmetric first-order system

The index none represents the term without derivatives. Only the three
principal coefficient matrices are required to be symmetric.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

abbrev Slot := Option Index

def translate (v : Event) (f : Scalar) : Scalar := fun p => f (p + v)

def delta (h : ℝ) (k : Index) (f : Scalar) : Scalar :=
  fun p => (f (p + h • axis k) - f (p + (-h) • axis k)) / (2*h)

def step (h : ℝ) : Slot → Scalar → Scalar
  | none, f => f
  | some k, f => delta h k f

def order : Slot → ℕ
  | none => 0
  | some _ => 1

def first : Slot → Scalar → Scalar
  | none, f => f
  | some k, f => dir (axis k) f

variable {f g : Scalar} {ι : Type} {K : Set Space}

theorem smooth_delta (hf : ContDiff ℝ ∞ f) (h k) : ContDiff ℝ ∞ (delta h k f) := by
  exact ((hf.comp (contDiff_id.add (contDiff_const (c := h • axis k)))).sub
    (hf.comp (contDiff_id.add (contDiff_const (c := (-h) • axis k))))).div_const _

theorem smooth_step (hf : ContDiff ℝ ∞ f) (h b) : ContDiff ℝ ∞ (step h b f) := by
  cases b
  · exact hf
  exact smooth_delta hf _ _

theorem dir_translate (hf : ContDiff ℝ ∞ f) (v d : Event) :
    dir d (translate v f) = translate v (dir d f) := by
  funext p
  have e : HasFDerivAt (translate v f) _ p :=
    ((hf.differentiable (by simp) (p+v)).hasFDerivAt).comp p
      ((hasFDerivAt_id p).add_const v)
  rw [dir,e.fderiv]
  rfl

theorem step_dir (hf : ContDiff ℝ ∞ f) (h b d) :
    dir d (step h b f) = step h b (dir d f) := by
  cases b with
  | none => rfl
  | some k =>
    let z := translate (h • axis k) f - translate ((-h) • axis k) f
    have hs (v) : ContDiff ℝ ∞ (translate v f) := hf.comp (contDiff_id.add contDiff_const)
    have hz : ContDiff ℝ ∞ z := (hs _).sub (hs _)
    funext p
    have eq : step h (some k) f = (2*h)⁻¹ • z := by
      funext y
      exact div_eq_inv_mul _ _
    rw [eq,dir,((hz.differentiable (by simp) p).hasFDerivAt.const_smul (2*h)⁻¹).fderiv]
    change (2*h)⁻¹ * dir d z p = _
    rw [← div_eq_inv_mul]
    rw [show dir d z = _ from dir_sub (hs _) (hs _) d,dir_translate hf,dir_translate hf]
    rfl

theorem step_sub (h b) (f g : Scalar) : step h b (f-g) = step h b f - step h b g := by
  cases b with
  | none => rfl
  | some k =>
    funext p
    simp only [step,delta,Pi.sub_apply]
    ring

structure Coeff (ι : Type) where
  entry : Slot → ι → ι → Scalar
  symm : ∀ k i j, entry (some k) i j = entry (some k) j i

def Coeff.In (A : Coeff ι) (K : Set Space) := ∀ b i j, Localized K (A.entry b i j)

variable [Fintype ι] (A : Coeff ι)

def action (D : Slot → Scalar → Scalar) (u : Vector ι) : Vector ι :=
  fun i => ∑ b, ∑ j, A.entry b i j * D b (u j)

def stencil (h : ℝ) := action A (step h)

def spatial := action A first

variable {A} {u : Vector ι}

theorem Coeff.In.stencil (ha : A.In K) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (h i) :
    Localized K (stencil A h u i) :=
  Localized.sum Finset.univ fun b => Localized.sum Finset.univ fun j =>
    (ha b i j).mul (smooth_step (hu j) h b)

theorem stencil_sub (h) (u v : Vector ι) :
    stencil A h (u-v) = stencil A h u - stencil A h v := by
  funext i
  simp only [stencil,action,Pi.sub_apply,step_sub,mul_sub,Finset.sum_sub_distrib]

@[simp] theorem stencil_zero (h) : stencil A h 0 = 0 := by
  simpa using (stencil_sub (A := A) h 0 0)

end
end Theory.Hyperbolic
