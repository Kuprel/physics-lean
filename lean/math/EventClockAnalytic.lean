import math.EventRotationFlow

/-!
# Analyticity without assuming an analytic tidal history

The rotating-force constraint makes the two position blocks solve a
constant linear differential equation. Their joint trajectory is an
operator exponential even in the presence of a drifting mode.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open NormedSpace Set
open scoped Matrix.Norms.Operator

theorem analytic_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) {x : ℝ → E}
    (law : ∀ t, HasDerivAt x (L (x t)) t) :
    AnalyticOnNhd ℝ x univ := by
  let y (t : ℝ) := exp (t • L) (x 0)
  have d (t : ℝ) : HasDerivAt y (L (y t)) t := by
    have h := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t (x 0))
    rw [map_zero,add_zero] at h
    exact h
  have e : x = y := Dyson.trajectory_unique (L := fun _ => L) continuous_const law d
    (a := 0) (by simp [y])
  rw [e]
  intro t _
  have a : AnalyticAt ℝ (fun u : ℝ => u • L) t := analyticAt_id.fun_smul analyticAt_const
  have b := (exp_analytic (𝕂 := ℝ) (t • L)).comp (f := fun u : ℝ => u • L) a
  exact ((ContinuousLinearMap.apply ℝ E (x 0)).analyticAt _).comp b

variable {m : ℕ}

def blockGenerator (K W : Screen m) : Data m →L[ℝ] Data m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (p.1*W-W*p.1-p.2*K,p.1+(p.2*W-W*p.2))
    map_add' := by
      intro p q
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,add_mul,mul_add] <;> abel
    map_smul' := by
      intro c p
      apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Matrix.smul_mul,Matrix.mul_smul,smul_sub,
        smul_add,RingHom.id_apply] }

variable [NeZero m] {F : Tidal m} {Ω : Screen m}

theorem Rotating.analytic (h : Rotating F Ω) : AnalyticOnNhd ℝ (B F) univ := by
  let x := fun t => (A F t,B F t)
  let L := blockGenerator (F.K 0) Ω
  have law (t : ℝ) : HasDerivAt x (L (x t)) t := by
    have a : HasDerivAt (A F) (C F t) t := (deviation F.cont 0 (1,0) t).velocity
    have b : HasDerivAt (B F) (D F t) t := (deviation F.cont 0 (0,1) t).velocity
    rw [(h.constraints t).2] at a
    rw [sub_eq_iff_eq_add'.mp (h.constraints t).1] at b
    exact a.prodMk b
  have k := analytic_solution L law
  intro t p
  exact ((ContinuousLinearMap.snd ℝ (Screen m) (Screen m)).analyticAt (x t)).comp (k t p)

end
end Theory.JacobiEvolution.Coupled.Full
