import math.EventSaturationProfile

/-!
# Corrections vanishing to third order at the receiver

Every difference of two trial profiles is divisible by the
cube of the displacement. Restricting the finite corrections
to this same form protects the quadratic energy margin.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

def shift : jets 20 →ₗ[ℝ] jets 20 where
  toFun f := by
    refine ⟨fun r => ((r-20)*(f.val r).1,(f.val r).1+(r-20)*(f.val r).2),
      ?_,fun r => ?_,fun r h => ?_⟩
    · have v := f.property.1
      fun_prop
    · apply (((hasDerivAt_id' r).sub_const 20).mul (f.property.2.1 r)).congr_deriv
      simp
    simp [f.property.2.2 r h]
  map_add' f g := by
    apply Subtype.ext
    funext r
    apply Prod.ext
    · exact mul_add _ _ _
    change ((f.val r).1 + (g.val r).1) + (r-20)*((f.val r).2 + (g.val r).2) =
      (f.val r).1 + (r-20)*(f.val r).2 + ((g.val r).1 + (r-20)*(g.val r).2)
    ring
  map_smul' c f := by
    apply Subtype.ext
    funext r
    apply Prod.ext
    · exact mul_left_comm _ _ _
    change c*(f.val r).1 + (r-20)*(c*(f.val r).2) =
      c*((f.val r).1 + (r-20)*(f.val r).2)
    ring

def cube := shift.comp (shift.comp shift)
def profile (n : ℕ) := shift (basic n)

theorem shifted (f : jets 20) (r : ℝ) :
    (shift f).val r = ((r-20)*(f.val r).1,(f.val r).1+(r-20)*(f.val r).2) := rfl

theorem third (f : jets 20) (r : ℝ) :
    (cube f).val r = ((r-20)^3*(f.val r).1,3*(r-20)^2*(f.val r).1+(r-20)^3*(f.val r).2) := by
  simp only [cube,LinearMap.comp_apply,shifted,Prod.mk.injEq]
  constructor <;> ring

theorem initial (n : ℕ) : (profile n).val 20 = (0,-1/8020) := by
  rw [profile,shifted,fixed]
  simp

theorem ext {f g : jets 20} (h : ∀ r, (f.val r).1 = (g.val r).1) : f = g := by
  apply Subtype.ext
  funext r
  have p := f.property.2.1 r
  rw [show (fun r => (f.val r).1) = (fun r => (g.val r).1) from funext h] at p
  exact Prod.ext (h r) (p.unique (g.property.2.1 r))

theorem decomposition (n : ℕ) :
    cube ((n:ℝ) • basic n) = profile 0 - profile n := by
  apply ext
  intro r
  rw [third]
  change (r-20)^3*((n:ℝ)*((basic n).val r).1) =
    ((profile 0).val r).1-((profile n).val r).1
  simp only [profile,shifted,value,main,fade,Nat.cast_zero,zero_mul,add_zero,div_one]
  field_simp
  ring

theorem quadratic (n : ℕ) {r : ℝ} (h : |r-20| ≤ 1) :
    (r-20)^2 ≤ 1+((profile n).val r).1+(r^3+r)*((profile n).val r).2 := by
  have w := bound n h
  rw [P,add_sub_cancel] at w
  exact w

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
