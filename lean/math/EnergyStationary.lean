import math.EnergyLaplace

/-!
# Time translation on spatially invariant readings

Assume positivity under reflection in time and monotonicity of
the axial value. These supply the bounded flow used to obtain
positive exponential tests for signed spatial combinations.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open WilsonForms WilsonForms.Combo

abbrev Point := Ioi (0:ℝ) × Stage

def orbit (F : ℝ → ℝ → ℝ) (t : ℝ) (u v : Point) :=
  F (t + u.1.val + v.1.val) ‖v.2-u.2‖

def forward (s : ℝ) (u : Point) : Point :=
  (⟨max s 0 + u.1.val,mem_Ioi.mpr (add_pos_of_nonneg_of_pos (le_max_right _ _) (mem_Ioi.mp u.1.property))⟩,u.2)

structure SignedKernel (F : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ v, 0 ≤ pair (orbit F 0) v v
  anti : AntitoneOn (fun r => F r 0) (Ioi 0)
  clock : ∀ r t, 0 < t → ContinuousAt (fun y => F y r) t
  space : ∀ t, 0 < t → Continuous (F t)

variable {F : ℝ → ℝ → ℝ}

theorem orbit_sym (F : ℝ → ℝ → ℝ) (t : ℝ) (u v : Point) : orbit F t u v = orbit F t v u := by
  rw [orbit,orbit,norm_sub_rev,add_right_comm]

theorem orbit_move {s : ℝ} (h : 0 ≤ s) (t : ℝ) (u v : Point) :
    orbit F t (forward s u) v = orbit F (t+s) u v := by
  simp only [orbit,forward,max_eq_left h,add_assoc]

theorem SignedKernel.bounded (h : SignedKernel F) (u v : Point) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → |orbit F t u v| ≤ M := by
  refine ⟨(orbit F 0 u u+orbit F 0 v v)/2,fun t p => ?_⟩
  have q : orbit F 0 (forward t u) (forward t u) ≤ orbit F 0 u u := by
    simp only [orbit,forward,sub_self,norm_zero,zero_add,max_eq_left p]
    have k : 0 < u.1.val := u.1.property
    exact h.anti (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by linarith)
  have a := h.pos (sub (atom (forward t u)) 1 (atom v))
  have b := h.pos (sub (atom (forward t u)) (-1) (atom v))
  simp only [left,right,atom_pair,orbit_sym F 0 v (forward t u)] at a b
  have e : orbit F 0 (forward t u) v = orbit F t u v := by rw [orbit_move p,zero_add]
  exact abs_le.mpr ⟨by linarith only [q,e,b],by linarith only [q,e,a]⟩

def SignedKernel.flow (h : SignedKernel F) : Flow Point where
  K := orbit F
  move := forward
  symm t _ := orbit_sym F t
  add t _ _ p := orbit_move p t
  pos := h.pos
  bounded := h.bounded

theorem SignedKernel.tests (h : SignedKernel F) : Tests F := by
  apply LaplaceTests.flow_positive h.flow
  · exact fun u v => h.clock ‖v-u‖
  intro b p
  refine ⟨fun u => (⟨b/2,half_pos p⟩,u),fun t _ u v => ?_⟩
  change F (t + b/2 + b/2) ‖v-u‖ = F (t+b) ‖v-u‖
  rw [add_assoc,add_halves]

end
end Theory.RadialEnergy
