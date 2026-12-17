import FromAxioms.NullSectionBounds

/-!
# Linearity of the point-split limits

A profile records a two-point remainder, its first derivative and
the diagonal mixed derivative. The charge in this construction is
the integral over the full line.
-/
namespace FromAxioms.NullStress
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

def kernel (x : Space C) (a b : One) :=
  normal x (field C a) (field C b)

theorem Profile.read {x : Space C}
    (h : Profile C ℏ z A t (kernel x) e)
    (k : ∀ a b, Twice x (field C a) (field C b)) (m : ℝ) :
    (∀ y, SmoothAt x ℏ y) ∧ Bounds (stress x ℏ) ∧
    right x ℏ m z A t - left x ℏ m z A t = e := by
  obtain ⟨P,Q,T,a,b,c,d,i,w⟩ := h
  have p : covariance x ℏ = P := by
    funext y u v
    exact (a y u v 0).limUnder_eq
  have q : first x ℏ = Q := by
    funext y u v
    rw [first,p]
    exact (b y u v).deriv
  have r : stress x ℏ = T := by
    funext u y
    rw [stress,q]
    exact (c y u).deriv
  have s (y) : SmoothAt x ℏ y := by
    refine ⟨fun _ _ _ _ => k _ _,?_,?_,?_⟩
    · rw [p]
      exact a y
    · rw [p]
      exact fun u v => (b y u v).differentiableAt
    rw [q]
    exact fun u => (c y u).differentiableAt
  have j := on_disk s m z A t
  rw [r] at j
  rw [r,signed_charge _ _ _ z A t (i.congr j.symm),integral_congr_ae j]
  exact ⟨s,d,w⟩

theorem coherent (v : Core) (C : Cut) (ℏ m : ℝ) (z : ℂ) (A t : ℝ) :
    Profile C ℏ z A t (kernel (Core.state C v))
      (right (Core.state C v) ℏ m z A t - left (Core.state C v) ℏ m z A t) := by
  have i := (v.integrated ℏ C m z A t).1
  have j := on_disk (v.smooth C ℏ) m z A t
  refine ⟨covariance (Core.state C v) ℏ,first (Core.state C v) ℏ,
    stress (Core.state C v) ℏ,fun y => (v.smooth C ℏ y).limit,
    fun y u b => ((v.smooth C ℏ y).left u b).hasDerivAt,
    fun y u => ((v.smooth C ℏ y).mixed u).hasDerivAt,
    ⟨v.stress_zero_cont C ℏ,
      v.section_bounds C ℏ⟩,i.congr j,?_⟩
  rw [signed_charge _ _ _ z A t i,integral_congr_ae j]

end LinearDomain

end
end FromAxioms.NullStress
