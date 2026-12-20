import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tracking a cubic remainder under the diagram subtractions
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real

/-- The first three terms are subtracted before taking the residue.
All regulator limits are from positive values. -/
def Cubic (f : ℝ → ℝ) (a b c d : ℝ) :=
  Tendsto (fun e => (f e-(a+b*e+c*e^2))/e^3) (𝓝[>] 0) (𝓝 d)

theorem regulator : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

namespace Cubic
variable {f g : ℝ → ℝ} {a b c d A B C D : ℝ}

theorem value (h : Cubic f a b c d) : Tendsto f (𝓝[>] 0) (𝓝 a) := by
  have s := ((show Tendsto _ _ _ from h).mul (regulator.pow 3)).add
    (((tendsto_const_nhds (x := a)).add (regulator.const_mul b)).add ((regulator.pow 2).const_mul c))
  simp only [zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (show 0 < e from he).ne'),sub_add_cancel]

theorem const (a : ℝ) : Cubic (fun _ => a) a 0 0 0 := by
  simp [Cubic]

theorem variable_eq : Cubic (fun e => e) 0 1 0 0 := by
  simp [Cubic]

theorem change (h : Cubic f a b c d) (e : f =ᶠ[𝓝[>] 0] g) : Cubic g a b c d := by
  apply Tendsto.congr' _ h
  filter_upwards [e] with t ht
  rw [ht]

theorem coeffs (h : Cubic f a b c d) (e : a = A) (u : b = B) (v : c = C) (w : d = D) :
    Cubic f A B C D := by rwa [← e,← u,← v,← w]

theorem plus (h : Cubic f a b c d) (k : Cubic g A B C D) :
    Cubic (fun e => f e+g e) (a+A) (b+B) (c+C) (d+D) := by
  apply (Tendsto.add h k).congr
  intro e
  ring

theorem minus (h : Cubic f a b c d) (k : Cubic g A B C D) :
    Cubic (fun e => f e-g e) (a-A) (b-B) (c-C) (d-D) := by
  apply (Tendsto.sub h k).congr
  intro e
  ring

theorem scale (r : ℝ) (h : Cubic f a b c d) :
    Cubic (fun e => r*f e) (r*a) (r*b) (r*c) (r*d) := by
  apply (Tendsto.const_mul r h).congr
  intro e
  ring

theorem times (h : Cubic f a b c d) (k : Cubic g A B C D) :
    Cubic (fun e => f e*g e) (a*A) (a*B+b*A) (a*C+b*B+c*A) (a*D+b*C+c*B+d*A) := by
  have p := ((tendsto_const_nhds (x := a)).add (regulator.const_mul b)).add
    ((regulator.pow 2).const_mul c)
  have r := (((Tendsto.mul h k.value).add (p.mul k)).add_const (b*C+c*B)).add
    (regulator.const_mul (c*C))
  rw [show d*A+(a+b*0+c*0^2)*D+(b*C+c*B)+c*C*0 = a*D+b*C+c*B+d*A by ring] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have n : 0 < e := he
  field_simp
  ring

end Cubic

end
end Theory.PlaneWave.Diagram
