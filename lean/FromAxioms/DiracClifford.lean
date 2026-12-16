import FromAxioms.CauchyFlux

/-!
# Reflections of the Dirac current

Polarization of the squared free Hamiltonian gives the spatial
Clifford relations and the anticommutation with the mass matrix.
These determine the spin action of a spacelike reflection.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

def alpha (x : X) := D 0 (waveNumber x)
def beta := (free 1).mass

theorem alpha_symm (x : X) (u v : S) :
    ⟪alpha x u,v⟫_ℝ = ⟪u,alpha x v⟫_ℝ := by
  simp only [alpha,directional,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,velocity_symm]

theorem alpha_add (x y : X) (u : S) : alpha (x+y) u = alpha x u + alpha y u := by
  simp [alpha,directional,add_smul,Finset.sum_add_distrib]

theorem alpha_sq (x : X) (u : S) : alpha x (alpha x u) = ‖x‖^2 • u := by
  rw [alpha,square,wave_energy,← ofReal_pow,coe_smul]

theorem alpha_anti (x y : X) (u : S) :
    alpha x (alpha y u) + alpha y (alpha x u) = (2 * ⟪x,y⟫_ℝ) • u := by
  have h := alpha_sq (x+y) u
  rw [alpha_add,alpha_add,map_add,map_add,alpha_sq,alpha_sq,norm_add_sq_real] at h
  linear_combination (norm := module) (1:ℝ) • h

theorem beta_eq (u : S) : D 1 0 u = beta u := by simp [D,multiplier,freq,beta]

theorem beta_sq (u : S) : beta (beta u) = u := by
  have h := square 1 0 u
  simp [beta_eq,energy,freq] at h
  exact h

theorem beta_symm (u v : S) : ⟪beta u,v⟫_ℝ = ⟪u,beta v⟫_ℝ := by
  have h := hermitian 1 0 u v
  simp [multiplier,freq] at h
  exact (real_inner_eq_re_inner ℂ _ _).trans
    ((congrArg RCLike.re h).trans (real_inner_eq_re_inner ℂ _ _).symm)

theorem beta_pair (u v : S) : ⟪beta u,beta v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [beta_symm,beta_sq]

theorem beta_anti (x : X) (v : S) : alpha x (beta v) = -beta (alpha x v) := by
  have he (z : S) : D 1 (waveNumber x) z = beta z + alpha x z := by
    simp only [D,multiplier,_root_.add_apply,alpha,beta]
    simp [free]
  have h0 := energy_sq 0 (waveNumber x)
  rw [wave_energy,zero_pow (by decide : 2 ≠ 0),zero_add] at h0
  have h := square 1 (waveNumber x) v
  rw [he,he,map_add,map_add,beta_sq,alpha_sq,← ofReal_pow,coe_smul,energy_sq,
    ← h0] at h
  linear_combination (norm := module) (1:ℝ) • h


theorem alpha_pair (x y : X) (v : S) :
    ⟪alpha x v,alpha y v⟫_ℝ = ⟪x,y⟫_ℝ * density v := by
  have h := congrArg (fun w : S => ⟪v,w⟫_ℝ) (alpha_anti x y v)
  rw [inner_add_right,← alpha_symm x v,← alpha_symm y v,real_inner_comm (alpha x v),
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  unfold density
  linarith

theorem sandwich (x y : X) (v : S) :
    ⟪alpha x v,alpha y (alpha x v)⟫_ℝ =
      2 * ⟪x,y⟫_ℝ * ⟪flow v,x⟫_ℝ - ‖x‖^2 * ⟪flow v,y⟫_ℝ := by
  rw [alpha_symm,eq_sub_of_add_eq (alpha_anti x y (alpha x v)),alpha_sq,
    ContinuousLinearMap.map_smul_of_tower,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,current_pair,current_pair]
  rfl

def mink (p q : Event) := ⟪p.2,q.2⟫_ℝ - p.1*q.1
def current (v : S) : Event := (density v,flow v)

def mirror (p q : Event) : Event := q - (2 * mink p q) • p
def spinMirror (p : Event) : Op := beta * (alpha p.2 - (p.1:ℂ) • 1)

theorem spinMirror_apply (p : Event) (v : S) :
    spinMirror p v = beta (alpha p.2 v - p.1 • v) := by
  simp [spinMirror,coe_smul]

theorem mirror_time (p : Event) (hp : mink p p = 1) (v : S) :
    density (spinMirror p v) = (mirror p (current v)).1 := by
  have he : ‖p.2‖^2 - p.1 * p.1 = 1 := by
    simpa [mink,real_inner_self_eq_norm_sq] using hp
  unfold density
  rw [← real_inner_self_eq_norm_sq,spinMirror_apply,beta_pair]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm v (alpha p.2 v)]
  change _ = density v - 2 * (⟪p.2,flow v⟫_ℝ - p.1 * density v) * p.1
  rw [real_inner_comm (flow v),current_pair]
  unfold alpha density
  rw [velocity_norm,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  linear_combination ‖v‖^2 * he


theorem mirror_spatial (p : Event) (hp : mink p p = 1) (v : S) :
    flow (spinMirror p v) = (mirror p (current v)).2 := by
  have he : ‖p.2‖^2 - p.1 * p.1 = 1 := by
    simpa [mink,real_inner_self_eq_norm_sq] using hp
  apply ext_inner_right ℝ
  intro y
  rw [current_pair,spinMirror_apply]
  change ⟪beta _,alpha y (beta _)⟫_ℝ =
    ⟪flow v - (2 * (⟪p.2,flow v⟫_ℝ - p.1 * density v)) • p.2,y⟫_ℝ
  rw [beta_anti,inner_neg_right,beta_pair,map_sub,ContinuousLinearMap.map_smul_of_tower,
    inner_sub_left,inner_sub_right,inner_sub_right,sandwich,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    ← alpha_symm y v,alpha_pair,alpha_pair,real_inner_comm p.2 y,
    inner_sub_left,real_inner_smul_left,real_inner_comm (flow v) p.2]
  change _ = ⟪flow v,y⟫_ℝ - 2 * (⟪flow v,p.2⟫_ℝ - p.1 * density v) * ⟪p.2,y⟫_ℝ
  rw [current_pair y v]
  unfold alpha
  linear_combination ⟪v,D 0 (waveNumber y) v⟫_ℝ * he

theorem mirror_action (p : Event) (hp : mink p p = 1) (v : S) :
    current (spinMirror p v) = mirror p (current v) :=
  Prod.ext (mirror_time p hp v) (mirror_spatial p hp v)


end
end FromAxioms.DiracHamiltonian
