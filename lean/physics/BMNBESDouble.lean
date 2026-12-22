import math.BMNBESDouble
import physics.BMNBESSeries

/-!
# The full complex Fourier charge expansion at opposite momenta
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real
open Complex (I)

variable {h x w : ℝ}

theorem half_sum (h x : ℝ) (hw : 0 < w) :
    HasSum (fun p => (halfTerm h x w p:ℂ)) ↑(phase h x w / 2) := by
  rw [Complex.hasSum_ofReal,phase,extra,← mul_assoc]
  exact ((series_sum h x hw).mul_left _).div_const 2

theorem charge_sum (hh : 0 < h) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+16*h^2*sin x^2) :
    HasSum (terms h x (-x) w) ↑(phase h x w) ∧
    HasSum (terms h (-x) x w) (-↑(phase h x w)) := by
  have v (p : Pair) : (increasing p).2+1 = upper p := by
    simp only [increasing,upper,lower]
    omega
  have a : terms h x (-x) w ∘ increasing = fun p => (halfTerm h x w p:ℂ) := by
    funext p
    rw [Function.comp_apply,terms,v,← ordered_half hh hs hw e]
    rfl
  have b : (terms h x (-x) w ∘ Prod.swap) ∘ increasing =
      fun p => (halfTerm h x w p:ℂ) := by
    funext p
    rw [Function.comp_apply,Function.comp_apply,terms,Prod.fst_swap,Prod.snd_swap,v,
      ← ordered_half hh hs hw e,← opposite_swap]
    rfl
  have f := double_sum (f := terms h x (-x) w) (a := ↑(phase h x w / 2))
    (by rw [a]; exact half_sum _ _ hw) (by rw [b]; exact half_sum _ _ hw)
    (terms_even _ _ _ _)
  rw [← Complex.ofReal_add,add_halves] at f
  refine ⟨f,(Equiv.prodComm ℕ ℕ).hasSum_iff.mp ?_⟩
  simpa only [Function.comp_def,Equiv.prodComm_apply,reversed] using f.neg

end
end Theory.PlaneWave.BES
