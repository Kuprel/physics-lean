import math.BMNRates

/-!
# The large J limit and the cancellation of the first inverse power
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Filter Topology

theorem tail_limit {f : ℝ → ℝ → ℝ → ℝ}
    (c : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (n : ℕ) :
    Tendsto (fun J => f (spacing J) (shape J n) (curvature J n)) atTop
      (𝓝 (f 0 1 (phaseSize n^2/6))) :=
  (c.tendsto _).comp (spacing_zero.prodMk_nhds ((shape_one n).prodMk_nhds (curvature_limit n)))

theorem tail_one (n : ℕ) :
    Tendsto (fun J => firstTail (spacing J) (shape J n) (curvature J n))
      atTop (𝓝 (1-phaseSize n^2/3)) := by
  rw [show 1-phaseSize n^2/3 = firstTail 0 1 (phaseSize n^2/6) by unfold firstTail; ring]
  exact tail_limit (f := firstTail) (by unfold firstTail; fun_prop) n

theorem tail_two (n : ℕ) :
    Tendsto (fun J => secondTail (phaseSize n) (spacing J) (shape J n) (curvature J n))
      atTop (𝓝 (10+2*phaseSize n^2/3)) := by
  rw [show 10+2*phaseSize n^2/3 = secondTail (phaseSize n) 0 1 (phaseSize n^2/6) by
    unfold secondTail; ring]
  exact tail_limit (f := secondTail _) (by unfold secondTail; fun_prop) n

theorem spacing_scaled : Tendsto (fun J : ℕ => (J:ℝ)*spacing J) atTop (𝓝 1) := by
  have e : ∀ J : ℕ, (J:ℝ)*spacing J = 1-spacing J := by
    intro J
    unfold spacing
    field_simp
    ring
  simp_rw [e]
  simpa using spacing_zero.const_sub 1

theorem first_limit (n : ℕ) :
    Tendsto (fun J => firstCoeff J n) atTop (𝓝 ((n:ℝ)^2)) := by
  simp_rw [first_factor]
  simpa using (((spacing_zero.const_sub 1).pow 2).mul ((shape_one n).pow 2)).const_mul
    ((n:ℝ)^2)

theorem second_limit (n : ℕ) :
    Tendsto (fun J => secondCoeff J n) atTop (𝓝 (-(n:ℝ)^4/4)) := by
  have e (J : ℕ) := eq_sub_of_add_eq (second_finite J n)
  simp_rw [e]
  simpa [neg_div] using ((((spacing_zero.pow 2).mul (tail_two n)).const_mul
    ((n:ℝ)^4/4)).sub_const ((n:ℝ)^4/4))

theorem first_rate (n : ℕ) :
    Tendsto (fun J : ℕ => J * (firstCoeff J n - (n:ℝ)^2))
      atTop (𝓝 (-2*(n:ℝ)^2)) := by
  have h := (spacing_scaled.mul
    ((spacing_zero.mul (tail_one n)).sub_const 2)).const_mul ((n:ℝ)^2)
  convert h using 2
  · rename_i J
    rw [first_finite]
    ring
  · ring

theorem next_first (n : ℕ) :
    Tendsto (fun J : ℕ => (J:ℝ)^2 * (firstCoeff J n - (n:ℝ)^2) + 2*J*n^2)
      atTop (𝓝 ((n:ℝ)^2*(3-phaseSize n^2/3))) := by
  have h := ((spacing_scaled.const_mul 2).add ((spacing_scaled.pow 2).mul
    (tail_one n))).const_mul ((n:ℝ)^2)
  convert h using 2
  · rename_i J
    rw [first_finite]
    generalize firstTail (spacing J) (shape J n) (curvature J n) = c
    unfold spacing
    field_simp
    ring
  · ring

theorem second_rate (n : ℕ) :
    Tendsto (fun J : ℕ => (J:ℝ)^2 * (secondCoeff J n + (n:ℝ)^4/4))
      atTop (𝓝 ((n:ℝ)^4*(5/2+phaseSize n^2/6))) := by
  have h := ((spacing_scaled.pow 2).mul (tail_two n)).const_mul ((n:ℝ)^4/4)
  convert h using 2
  · rename_i J
    rw [second_finite]
    ring
  · ring

end
end Theory.PlaneWave
