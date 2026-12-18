import math.RuelleLocality

/-!
# Existence of Haag–Ruelle limits

The derivative of a single packet kills the vacuum. Moving it to the
right costs finitely many rapidly decreasing commutators. This gives a
norm-integrable derivative for the product on each scattering ray.
-/
namespace Theory.Ruelle.Packets
open Filter ContinuousLinearMap
open scoped Topology
noncomputable section

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : Packets I H) (Ω : H)

/-- The isolated one-particle restriction is stationary after compensation
by the free time evolution. -/
def Stationary := ∀ i t, P.create i t Ω = P.create i 0 Ω

def state : List I → ℝ → H
  | [], _ => Ω
  | i :: l, t => P.create i t (state l t)

def velocity : List I → ℝ → H
  | [], _ => 0
  | i :: l, t => P.speed i t (P.state Ω l t) + P.create i t (velocity l t)

def limit (l : List I) := limUnder atTop (P.state Ω l)

theorem tame (l : List I) : Tame (P.state Ω l) := by
  induction l with
  | nil => exact Tame.const _
  | cons i l ih => exact (P.growth i).act ih

theorem deriv (l : List I) (t : ℝ) : HasDerivAt (P.state Ω l) (P.velocity Ω l t) t := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons i l ih =>
    have hr := (restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (P.smooth i t)
    exact hr.clm_apply ih

theorem continuous (l : List I) : Continuous (P.velocity Ω l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    exact ((P.cont i).clm_apply (continuous_iff_continuousAt.2
      (fun t => (P.deriv Ω l t).continuousAt))).add
      ((continuous_iff_continuousAt.2 (fun t => (P.smooth i t).continuousAt)).clm_apply ih)

theorem through (A : ℝ → Op H) (z : ℂ) (h : ∀ t, A t Ω = z • Ω)
    (l : List I) (hl : ∀ j ∈ l, Separated A (P.create j)) :
    Rapid (fun t => A t (P.state Ω l t) - z • P.state Ω l t) := by
  induction l with
  | nil => simpa [state, h] using (Rapid.zero (E := H))
  | cons i l ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp hl
    apply ((Rapid.act h₁ (P.tame Ω l)).add ((P.growth i).act_rapid (ih h₂))).congr
    filter_upwards with t
    simp only [bracket, sub_apply, mul_apply_eq_comp, state, map_sub, map_smul]
    abel

theorem speed_vacuum (h : P.Stationary Ω) (i : I) (t : ℝ) : P.speed i t Ω = 0 := by
  have hk : (fun u => P.create i u Ω) = (fun _ => P.create i 0 Ω) := funext (h i)
  have hd : HasDerivAt (fun u => P.create i u Ω) (P.speed i t Ω) t :=
    ((ContinuousLinearMap.apply ℂ H Ω).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (P.smooth i t)
  rw [hk] at hd
  exact hd.unique (hasDerivAt_const t _)

theorem decay (h : P.Stationary Ω) (l : List I) (hl : l.Pairwise P.disjoint) :
    Rapid (P.velocity Ω l) := by
  induction l with
  | nil => exact Rapid.zero
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    have hu := P.through Ω (P.speed i) 0 (fun t => by simp [P.speed_vacuum Ω h])
      l (fun j hj => P.derivative_pair (hi j hj))
    simp only [zero_smul, sub_zero] at hu
    exact hu.add ((P.growth i).act_rapid (ih hl))

theorem scattering_limit (h : P.Stationary Ω) {l : List I} (hl : l.Pairwise P.disjoint) :
    Tendsto (P.state Ω l) atTop (𝓝 (P.limit Ω l)) :=
  (P.decay Ω h l hl).cook (P.continuous Ω l) (P.deriv Ω l)

end
end Theory.Ruelle.Packets
