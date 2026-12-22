import math.CHSHCertification
import physics.CHSHSinglet
import physics.CHSHTensor

/-!
# Robust CHSH certification and its zero-deficit specialization
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A B : Side H} {v : H} {δ : ℝ}

/-- State-dependent errors, evaluated with the same isometries and auxiliary vector. -/
structure Certified (A B : Side H) (v u : H) (ε : ℝ) : Prop where
  unit : ‖u‖ = 1
  state : ‖extract A B v - singlet u‖ ≤ ε
  az : ‖extract A B (A.Z v) - left.Z (singlet u)‖ ≤ ε
  ax : ‖extract A B (A.X v) - left.X (singlet u)‖ ≤ ε
  bz : ‖extract A B (B.Z v) - right.Z (singlet u)‖ ≤ ε
  bx : ‖extract A B (B.X v) - right.X (singlet u)‖ ≤ ε

theorem robust (h : Separated A B) (hv : ‖v‖ = 1)
    (hq : 2*√2 - score A B v ≤ δ) :
    ∃ u : H, ‖extract A B v - singlet u‖ ≤ 16 * error δ ∧ Certified A B v u (bound δ) := by
  obtain ⟨u,hu,d⟩ := normalized hv (w := extract A B v) (by rw [LinearIsometry.norm_map,hv])
  have k : ‖extract A B v - singlet u‖ ≤ 16 * error δ := by
    linarith only [d,distance h hv hq]
  have e : 0 ≤ error δ := Real.sqrt_nonneg _
  have k' : ‖extract A B v - singlet u‖ ≤ bound δ := by unfold bound; linarith only [e,k]
  obtain ⟨hx,hy⟩ := action_errors h hv hq
  refine ⟨u,k,hu,k',?_,measured left.X hx k,?_,measured right.X hy k⟩
  · rw [first_z,← map_sub,LinearIsometry.norm_map]
    exact k'
  · rw [second_z h,← map_sub,LinearIsometry.norm_map]
    exact k'

theorem maximal (h : Separated A B) (hv : ‖v‖ = 1) (hq : score A B v = 2*√2) :
    ∃ u : H, ‖u‖ = 1 ∧ extract A B v = singlet u ∧
      extract A B (A.Z v) = left.Z (singlet u) ∧
      extract A B (A.X v) = left.X (singlet u) ∧
      extract A B (B.Z v) = right.Z (singlet u) ∧
      extract A B (B.X v) = right.X (singlet u) := by
  obtain ⟨u,_,cert⟩ := robust h hv (δ := 0) (by rw [hq,sub_self])
  have eq {x y : Bits H} (e : ‖x-y‖ ≤ bound 0) : x = y := by
    simpa [bound_zero,sub_eq_zero] using e
  exact ⟨u,cert.unit,eq cert.state,eq cert.az,eq cert.ax,eq cert.bz,eq cert.bx⟩

theorem sharp {u : H} (hu : ‖u‖ = 1) : score left right (singlet u) = 2*√2 := by
  have z : left.Z (singlet u) = plus right (singlet u) := by
    rw [effective_z]
    apply ext <;> apply ext <;> simp [left,singlet,z_apply,both_apply]
  have x : left.X (singlet u) = minus right (singlet u) := by
    rw [effective_x]
    apply ext <;> apply ext <;> simp [left,singlet,x_apply,both_apply]
  have k := squares left right ((singlet_norm u).trans hu)
  rw [z,x,sub_self,sub_self,norm_zero] at k
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (show √2 * (2 * √2 - score left right (singlet u)) = 0 by
    linarith only [k])).resolve_left (by positivity))).symm

theorem robust_absolute (h : Separated A B) (hv : ‖v‖ = 1)
    (hq : 2*√2 - |score A B v| ≤ δ) :
    (∃ u, Certified A B v u (bound δ)) ∨
    (∃ u, Certified A (flipSigns B) v u (bound δ)) := by
  rcases le_total 0 (score A B v) with hp | hn
  · rw [abs_of_nonneg hp] at hq
    obtain ⟨u,_,w⟩ := robust h hv hq
    exact Or.inl ⟨u,w⟩
  · rw [abs_of_nonpos hn,← reverse_score] at hq
    obtain ⟨u,_,w⟩ := robust h.flip hv hq
    exact Or.inr ⟨u,w⟩

end
end Theory.Rigidity
