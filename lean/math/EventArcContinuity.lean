import math.EventFlashKernel

/-!
# Continuity on the rectangle of outgoing rays

The deflection and time integrands are continuous jointly in
radius and impact parameter on every rectangle with positive
radial speed.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set intervalIntegral

variable {a s o u v : ℝ} {G : Exterior}

theorem integrate_arc {f : ℝ → ℝ → ℝ} (p : s ≤ o) (l : 0 ≤ v)
    (c : ContinuousOn (Function.uncurry f) (Icc 0 v ×ˢ Icc s o)) :
    ContinuousOn (fun u => ∫ r in s..o, f u r) (Icc 0 v) := by
  let m (u r : ℝ) := f (max 0 (min v u)) (max s (min o r))
  have cm : Continuous (Function.uncurry m) := by
    exact c.comp_continuous
      (f := fun z : ℝ × ℝ => (max 0 (min v z.1),max s (min o z.2)))
      (by fun_prop) (fun _ => ⟨⟨le_max_left _ _,max_le l (min_le_left _ _)⟩,
        ⟨le_max_left _ _,max_le p (min_le_left _ _)⟩⟩)
  apply (continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume)
    cm s o).continuousOn.congr
  intro u b
  apply integral_congr
  rw [uIcc_of_le p]
  intro r h
  simp only [m,min_eq_right b.2,max_eq_right b.1,min_eq_right h.2,max_eq_right h.1]

theorem Clear.joint (k : Clear G 1 v a) (h : a < s) :
    ContinuousOn (Function.uncurry (turnRate G)) (Icc 0 v ×ˢ Icc s o) ∧
    ContinuousOn (Function.uncurry (delayRate G)) (Icc 0 v ×ˢ Icc s o) := by
  let U := Icc 0 v ×ˢ Icc s o
  have z : ∀ q ∈ U, √G.h < q.2 := fun _ w => k.above.trans_lt (h.trans_le w.2.1)
  have b : ∀ q ∈ U, q.2 ^ 2 ≠ 0 := fun q w => pow_ne_zero _ (radial_pos (z q w)).ne'
  have c : ContinuousOn (fun q : ℝ × ℝ => (q.2)^2) U := by fun_prop
  have e : ContinuousOn (fun q : ℝ × ℝ => G.F (q.2^2)) U :=
    (show ContinuousOn G.F (Ici G.h) from fun y u =>
      (G.first y u).continuousAt.continuousWithinAt).comp c
        (fun q w => (inside (z q w)).le)
  have m : ContinuousOn (fun q : ℝ × ℝ => speed G 1 q.1 q.2) U :=
    (continuousOn_const.sub ((continuousOn_fst.pow 2).mul (e.div c b))).sqrt
  have g : ∀ q ∈ U, speed G 1 q.1 q.2 ≠ 0 :=
    fun _ w => ((k.below w.1.1 w.1.2).positive (h.trans_le w.2.1)).ne'
  exact ⟨(continuousOn_fst.div c b).div m g,
    (continuousOn_const.div e (fun q w => (lapse_pos (z q w)).ne')).div m g⟩

end
end Theory.EventGeometry.Spherical.Optics
