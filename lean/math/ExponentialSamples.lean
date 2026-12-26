import Mathlib
import math.Irreducible

/-!
# Two samples determine a complex exponential

Compare exp(t z) at two real arguments with irrational ratio. Equality
extends from the generated subgroup to all real times by continuity.
The derivative at zero then identifies the exponent, including the phase.
-/

namespace Theory.ExponentialSamples
noncomputable section

def curve (z : ℂ) (t : ℝ) := Complex.exp (t • z)

theorem add (z : ℂ) (s t : ℝ) : curve z (s+t) = curve z s * curve z t := by
  rw [curve,add_smul,Complex.exp_add]
  rfl

theorem neg (z : ℂ) (t : ℝ) : curve z (-t) = (curve z t)⁻¹ := by
  rw [curve,neg_smul,Complex.exp_neg]
  rfl

theorem rate (z : ℂ) : HasDerivAt (curve z) z 0 := by
  simpa [curve] using! ((hasDerivAt_id' (0:ℝ)).smul_const z).cexp

theorem identify {z w : ℂ} {s t : ℝ} (irr : Irrational (s/t))
    (u : curve z s = curve w s) (v : curve z t = curve w t) : z = w := by
  have d : DenseRange (fun x : AddSubgroup.closure ({s,t} : Set ℝ) => x.val) := by
    rw [DenseRange,Subtype.range_coe_subtype]
    exact dense_addSubgroupClosure_pair_iff.mpr irr
  have c (x) : Continuous (curve x) := by unfold curve; fun_prop
  have eq : curve z = curve w := by
    refine d.equalizer (c _) (c _) (funext fun ⟨x,hx⟩ => ?_)
    change curve z x = curve w x
    induction hx using AddSubgroup.closure_induction with
    | mem a ha =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl <;> assumption
    | zero => simp [curve]
    | add a b _ _ ha hb => rw [add,add,ha,hb]
    | neg a _ ha => rw [neg,neg,ha]
  have e := rate z
  rw [eq] at e
  exact e.unique (rate w)

end
end Theory.ExponentialSamples
