import math.AntiDeSitter
import math.EinsteinFromNull

/-!
# Smooth functions of one coordinate

A smooth scalar function becomes a field by composition with a
projection. Its other partial derivatives vanish, and the values along
the axis recover the original function.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Curvature
open scoped ContDiff
variable {n : ℕ}

structure Profile where
  fn : ℝ → ℝ
  smooth : ContDiff ℝ ∞ fn

namespace Profile
variable (p : Profile)

def rate : Profile :=
  ⟨deriv p.fn,(contDiff_infty_iff_deriv.mp p.smooth).2⟩

def field (i : Fin n) : SmoothFn n :=
  ⟨fun x => p.fn (x i),p.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Fin n → ℝ => x i))⟩

theorem partial_field (i j : Fin n) :
    smoothD n j (p.field i) = if i = j then p.rate.field i else 0 := by
  apply Subtype.ext
  funext x
  have h := ((p.smooth.differentiable (by simp)) (x i)).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) i x)
  rw [smoothD_apply]
  change fderiv ℝ (p.fn ∘ fun y : Fin n → ℝ => y i) x _ = _
  rw [h.fderiv]
  split <;> simp_all [field,rate]

theorem field_injective (i : Fin n) : Function.Injective (fun p : Profile => p.field i) := by
  intro a b h
  have e : a.fn = b.fn := funext fun t =>
    congrArg (point (fun _ => t)) h
  cases a
  cases b
  congr

theorem field_zero (i : Fin n) : p.field i = 0 ↔ ∀ t, p.fn t = 0 :=
  ⟨fun h t => congrArg (point (fun _ => t)) h, fun h => Subtype.ext (funext fun x => h (x i))⟩

def const (r : ℝ) : Profile := ⟨fun _ => r,contDiff_const⟩

theorem const_field (i : Fin n) (r : ℝ) : (const r).field i = algebraMap ℝ (SmoothFn n) r := rfl

end Profile
end
end Theory.EinsteinGeometry
