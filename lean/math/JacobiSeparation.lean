import math.JacobiCutoff

/-!
# Small scalar errors need not give a small intertwining error

At time π, adjacent energy levels pick up opposite signs. Consequently
the observable with no boundary potential is odd under this time step.
The other observable has expectation 1/4 at the last site, a time
eigenstate. Any isometry must pay for this mismatch in either its time
intertwining or its observable intertwining, even on that one state.
-/

namespace Theory.JacobiMoments
noncomputable section
open CyclicDictionary PhaseCharge Filter Real Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

variable {n : ℕ}

def last (n : ℕ) : Space n := EuclideanSpace.single (Fin.last n) 1

theorem last_unit (n : ℕ) : ‖last n‖ = 1 := by
  rw [last,EuclideanSpace.single,PiLp.norm_single,norm_one]

theorem last_mean (n : ℕ) (r : ℝ) :
    ⟪last n,step (wall n r) coupling (last n)⟫_ℂ = r := by
  rw [last,EuclideanSpace.inner_single_left,entry,Finset.sum_eq_single (Fin.last n)]
  · simp [path,wall]
  · intro j _ hj
    simp [EuclideanSpace.single,hj]
  · simp

theorem last_eigen (n : ℕ) (t : ℝ) :
    evolve levels t (last n) = phase (-levels n) t • last n := by
  ext i
  by_cases hi : i = Fin.last n
  · simp [evolve_apply,hi]
  simp [evolve_apply,last,EuclideanSpace.single,hi]

theorem half_period (i : ℕ) : phase (-levels i) π = (-1 : ℂ)^i := by
  have e : (π : ℝ) • (Complex.I * ↑(-levels i)) =
      (i:ℂ) * (-(π:ℂ) * Complex.I) := by
    simp [Complex.real_smul,levels]
    ring
  rw [phase,e,Complex.exp_natCast_mul,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
  simp

theorem flips (x : Space n) :
    step (wall n 0) coupling (evolve levels π x) =
      -evolve levels π (step (wall n 0) coupling x) := by
  ext i
  rw [entry,PiLp.neg_apply,evolve_apply,entry,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evolve_apply,half_period,half_period]
  simp only [path]
  split_ifs with e f g
  · simp [wall]
  · rw [f,pow_succ]
    ring
  · rw [g,pow_succ]
    ring
  · simp

theorem time_inner (t : ℝ) (x y : Space n) :
    ⟪evolve levels t x,evolve levels t y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [time_paired levels n,← (flow levels n).add]
  simp [(flow levels n).zero]

theorem mean_flip (x : Space n) :
    ⟪evolve levels π x,step (wall n 0) coupling (evolve levels π x)⟫_ℂ =
      -⟪x,step (wall n 0) coupling x⟫_ℂ := by
  rw [flips,inner_neg_right,time_inner]

theorem mean_shift (x : Space n) (r t : ℝ) :
    ⟪phase r t • x,step (wall n 0) coupling (phase r t • x)⟫_ℂ =
      ⟪x,step (wall n 0) coupling x⟫_ℂ := by
  unfold step
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,conjugate,← phase_add,neg_add_cancel]
  simp [phase]

theorem mean_distance (x y : Space n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x,step (wall n 0) coupling x⟫_ℂ - ⟪y,step (wall n 0) coupling y⟫_ℂ‖ ≤ ‖x-y‖ := by
  let B := step (n := n) (wall n 0) coupling
  have bound {z : Space n} (hz : ‖z‖ = 1) : ‖B z‖ ≤ 1/2 := by
    have e : ‖B z‖ ≤ ‖path n (wall n 0) coupling‖ * ‖z‖ :=
      (path n (wall n 0) coupling).l2_opNorm_mulVec z.ofLp
    rw [hz,mul_one] at e
    exact e.trans (contraction (by norm_num) _)
  have e : ⟪x,B x⟫_ℂ - ⟪y,B y⟫_ℂ = ⟪x-y,B x⟫_ℂ + ⟪B y,x-y⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right]
    unfold B
    rw [paired,paired]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (bound hx) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (bound hy) (norm_nonneg _)))).trans ?_
  linarith

def timeError (T : Space n →ₗᵢ[ℂ] Space n) : ℝ :=
  ‖T (evolve levels π (last n)) - evolve levels π (T (last n))‖

def observableError (T : Space n →ₗᵢ[ℂ] Space n) : ℝ :=
  ‖T (step (wall n (1/4)) coupling (last n)) - step (wall n 0) coupling (T (last n))‖

/-- Both errors are measured only on the last unit vector. This lower
bound is independent of dimension, and holds even without matching vacua. -/
theorem separation (T : Space n →ₗᵢ[ℂ] Space n) :
    1/4 ≤ observableError T + timeError T / 2 := by
  let x := T (last n)
  let z := ⟪x,step (wall n 0) coupling x⟫_ℂ
  have hx : ‖x‖ = 1 := (T.norm_map _).trans (last_unit n)
  have e : 2 * ‖z‖ ≤ timeError T := by
    have v := mean_distance (T (evolve levels π (last n))) (evolve levels π x)
      (by rw [T.norm_map,evolve_norm,last_unit]) (by rw [evolve_norm,hx])
    rw [mean_flip,last_eigen,map_smul,mean_shift,sub_neg_eq_add,← two_mul,norm_mul] at v
    norm_num at v
    simpa only [timeError,last_eigen,map_smul] using v
  have b : ‖((1/4 : ℝ) : ℂ) - z‖ ≤ observableError T := by
    have m := T.inner_map_map (last n) (step (wall n (1/4)) coupling (last n))
    rw [last_mean] at m
    rw [← m]
    unfold z x
    rw [← inner_sub_right]
    apply (norm_inner_le_norm _ _).trans
    rw [T.norm_map,last_unit,one_mul]
    exact le_rfl
  have a := norm_le_norm_add_norm_sub' ((1/4 : ℝ) : ℂ) z
  norm_num at a b
  linarith

/-- Uniformly tiny errors in *all* scalar responses coexist with a fixed
lower bound on matching just two operators on a single unit state. -/
theorem scalar_operator_gap (n : ℕ) :
    (∀ w, ‖data n (1/4) w - data n 0 w‖ ≤ (1/4 : ℝ)^n) ∧
    (∀ w, order w ≤ 2*n → data n (1/4) w = data n 0 w) ∧
    ∀ T : Space n →ₗᵢ[ℂ] Space n, 1/6 ≤ max (timeError T) (observableError T) := by
  refine ⟨uniform (by norm_num) (by norm_num) n,agree n _ _,fun T => ?_⟩
  linarith [separation T,le_max_left (timeError T) (observableError T),
    le_max_right (timeError T) (observableError T)]

open scoped Topology in
theorem no_asymptotic_intertwining :
    ¬ ∃ T : ∀ n, Space n →ₗᵢ[ℂ] Space n,
      Tendsto (fun n => timeError (T n)) atTop (𝓝 0) ∧
      Tendsto (fun n => observableError (T n)) atTop (𝓝 0) := by
  rintro ⟨T,h,g⟩
  have e : (1:ℝ)/4 ≤ 0 + 0/2 :=
    ge_of_tendsto (g.add (h.div_const 2)) (Eventually.of_forall fun n => separation (T n))
  norm_num at e

end
end Theory.JacobiMoments
