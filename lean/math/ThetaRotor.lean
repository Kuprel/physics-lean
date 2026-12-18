import math.AutonomousFlow

/-!
# Explicit Hamiltonian evolution of a periodic phase
-/
namespace Theory.ThetaRotor
noncomputable section
open Real Set Filter Topology
open scoped NNReal ContDiff
abbrev State := ℝ × ℝ

def energy (u : ℝ) (x : State) := x.2^2/2 + (1-cos (u+x.1))

def force (u : ℝ) (x : State) : State := (x.2,-sin (u+x.1))

def Motion (u : ℝ) (x : State) (y : ℝ → State) :=
  y 0 = x ∧ ∀ t, HasDerivAt y (force u (y t)) t

theorem hamilton (u a p : ℝ) :
    HasDerivAt (fun v => energy u (a,v)) (force u (a,p)).1 p ∧
    HasDerivAt (fun b => energy u (b,p)) (-(force u (a,p)).2) a := by
  constructor
  · unfold energy force
    convert (((hasDerivAt_id' p).fun_pow 2).div_const 2).add_const (1-cos (u+a)) using 1
    all_goals first | rfl | simp
  unfold energy force
  simpa using ((((hasDerivAt_id' a).const_add u).cos).const_sub 1).const_add (p^2/2)

theorem lipschitz (u : ℝ) : LipschitzWith 1 (force u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Prod.dist_eq,force,dist_neg_neg]
  refine max_le (le_max_right _ _) (le_trans ?_ (le_max_left _ _))
  simpa using (lipschitzWith_sin.dist_le_mul (u+x.1) (u+y.1))

theorem complete (u : ℝ) (x : State) : ∃! y, Motion u x y :=
  Autonomous.complete (lipschitz u) x

theorem conserved {u : ℝ} {x : State} {y : ℝ → State} (h : Motion u x y) (t : ℝ) :
    energy u (y t) = energy u x := by
  have d (s) : HasDerivAt (fun r => energy u (y r)) 0 s := by
    have l : HasDerivAt (fun t => (y t).1) (force u (y s)).1 s :=
      (hasFDerivAt_fst (𝕜:=ℝ) (p:=y s)).comp_hasDerivAt s (h.2 s)
    have k : HasDerivAt (fun t => (y t).2) (force u (y s)).2 s :=
      (hasFDerivAt_snd (𝕜:=ℝ) (p:=y s)).comp_hasDerivAt s (h.2 s)
    convert ((k.fun_pow 2).div_const 2).add (((l.const_add u).cos).const_sub 1) using 1
    all_goals first | rfl | (simp [force]; ring)
  exact (is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0).trans (congrArg (energy u) h.1)

theorem periodic (u : ℝ) (x : State) :
    energy u (x.1+2*π,x.2) = energy u x ∧
    force u (x.1+2*π,x.2) = force u x := by
  simp [energy,force,← add_assoc,cos_add_two_pi,sin_add_two_pi]

/-- A nonzero initial momentum actually moves the phase. -/
theorem moving {u : ℝ} {x : State} {y : ℝ → State} (h : Motion u x y)
    (hx : x.2 ≠ 0) : ∃ t, (y t).1 ≠ x.1 := by
  by_contra! e
  have d : HasDerivAt (fun t => (y t).1) (force u (y 0)).1 0 :=
    (hasFDerivAt_fst (𝕜:=ℝ) (p:=y 0)).comp_hasDerivAt 0 (h.2 0)
  rw [funext e,h.1] at d
  exact hx (d.unique (hasDerivAt_const _ _))

theorem fixed {u a : ℝ} (ha : cos (u+a) = 1) :
    Motion u (a,0) (fun _ => (a,0)) := by
  have s : sin (u+a) = 0 := by nlinarith [sin_sq_add_cos_sq (u+a)]
  refine ⟨rfl,fun t => ?_⟩
  rw [show force u (a,0) = 0 by simp [force,s]]
  exact hasDerivAt_const _ _


end
end Theory.ThetaRotor
