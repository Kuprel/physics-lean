import math.NullSectionBounds

/-!
# Linearity of the point-split limits

A profile records a two-point remainder, its first derivative and
the diagonal mixed derivative. The charge in this construction is
the integral over the full line.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

def Profile (C : Cut) (ℏ : ℝ) (z : ℂ) (A t : ℝ) (K : One → One → ℝ) (e : ℝ) : Prop :=
  ∃ (P Q : ℂ → ℝ → ℝ → ℝ) (T : ℝ → ℂ → ℝ),
    (∀ y u v a, Tendsto
      (fun n => K (probe C ℏ y u 0 n) (probe C ℏ y v a n)) atTop (𝓝 (P y u v))) ∧
    (∀ y u v, HasDerivAt (fun w => P y w v) (Q y u v) u) ∧
    (∀ y u, HasDerivAt (Q y u) (T u y) u) ∧ Bounds T ∧
    Integrable (density z A t T) ∧ (1/ℏ) * (∫ p, density z A t T p) = e

variable {C : Cut} {ℏ : ℝ} {z : ℂ} {A t : ℝ} {K L : One → One → ℝ} {e f : ℝ}

theorem Profile.add (h : Profile C ℏ z A t K e) (k : Profile C ℏ z A t L f) :
    Profile C ℏ z A t (fun x y => K x y + L x y) (e+f) := by
  obtain ⟨P,Q,T,a,b,c,d,i,r⟩ := h
  obtain ⟨U,V,R,g,j,l,o,m,w⟩ := k
  have eq : density z A t (fun u y => T u y + R u y) =
      fun p => density z A t T p + density z A t R p := by
    funext p
    simp only [density,mul_add]
  refine ⟨fun y u v => P y u v + U y u v,fun y u v => Q y u v + V y u v,
    fun u y => T u y + R u y,fun y u v s => (a y u v s).add (g y u v s),
    fun y u v => (b y u v).add (j y u v),fun y u => (c y u).add (l y u),d.add o,?_⟩
  rw [eq,integral_add i m,mul_add,r,w]
  exact ⟨i.add m,rfl⟩

theorem Profile.mul (h : Profile C ℏ z A t K e) (r : ℝ) :
    Profile C ℏ z A t (fun x y => r * K x y) (r*e) := by
  obtain ⟨P,Q,T,a,b,c,d,i,w⟩ := h
  have eq : density z A t (fun u y => r*T u y) =
      fun p => r * density z A t T p := by
    funext p
    unfold density
    ring
  refine ⟨fun y u v => r*P y u v,fun y u v => r*Q y u v,fun u y => r*T u y,
    fun y u v s => (a y u v s).const_mul r,fun y u v => (b y u v).const_mul r,
    fun y u => (c y u).const_mul r,d.mul r,?_⟩
  rw [eq,integral_const_mul,mul_left_comm (1/ℏ) r,w]
  exact ⟨i.const_mul r,rfl⟩

end LinearDomain

end
end Theory.NullStress
