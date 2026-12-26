import math.HeightExpansion

/-!
# Complex amplitudes, gains, missing entries and conditional probabilities
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate

structure Panel where
  x : ℂ
  y : ℂ
  z : ℂ
  w : ℂ

namespace Panel

variable (p : Panel)

def det := p.x*p.w - p.y*p.z
def ratio := (p.x*p.w) / (p.y*p.z)
def complete := p.x ≠ 0 ∧ p.y ≠ 0 ∧ p.z ≠ 0 ∧ p.w ≠ 0

noncomputable def read : Option ℂ :=
  if _h : p.x ≠ 0 ∧ p.y ≠ 0 ∧ p.z ≠ 0 ∧ p.w ≠ 0 then some p.ratio else none

theorem present (h : p.complete) : p.read = some p.ratio := by
  unfold complete at h
  rw [read,dite_eq_left h]

theorem missing (h : ¬p.complete) : p.read = none := by
  unfold complete at h
  rw [read,dite_eq_right h]

theorem test (h : p.complete) : p.det = 0 ↔ p.ratio = 1 := by
  rw [det,ratio,sub_eq_zero,div_eq_one_iff_eq (mul_ne_zero h.2.1 h.2.2.1)]

def adjust (r s u v : ℂ) : Panel :=
  ⟨r*u*p.x,r*v*p.y,s*u*p.z,s*v*p.w⟩

theorem gains (r s u v : ℂ) :
    (p.adjust r s u v).det = r*s*u*v*p.det := by
  simp only [adjust,det]
  ring

theorem invariant {r s u v : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    (p.adjust r s u v).read = p.read := by
  have c : (p.adjust r s u v).complete ↔ p.complete := by
    simp [adjust,complete,hr,hs,hu,hv]
  by_cases a : p.complete
  · rw [present _ (c.mpr a),present _ a]
    simp only [adjust,ratio]
    congr 1
    field_simp
  rw [missing _ (mt c.mp a),missing _ a]

theorem power_ratio :
    (‖p.x‖^2 * ‖p.w‖^2)/(‖p.y‖^2 * ‖p.z‖^2) = ‖p.ratio‖^2 := by
  rw [ratio,norm_div,norm_mul,norm_mul,div_pow,mul_pow,mul_pow]

end Panel

/-- A conditional trial has two distinguishable outputs. Its weights
are squared moduli with the chosen gains. Both zero means no trial. -/
def port (x y : ℂ) : Option ℝ :=
  if ‖x‖^2+‖y‖^2 = 0 then none else some (‖x‖^2 / (‖x‖^2+‖y‖^2))

theorem no_trial (x y : ℂ) : port x y = none ↔ x = 0 ∧ y = 0 := by
  rw [port]
  split
  next h =>
    have a : ‖x‖^2 = 0 := by nlinarith [sq_nonneg ‖y‖]
    have b : ‖y‖^2 = 0 := by linarith
    simp [norm_eq_zero.mp (sq_eq_zero_iff.mp a),norm_eq_zero.mp (sq_eq_zero_iff.mp b)]
  next h =>
    simp only [reduceCtorEq,false_iff]
    rintro ⟨rfl,rfl⟩
    simp at h

theorem normalize {x y : ℂ} (a : x ≠ 0 ∨ y ≠ 0) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, port x y = some t ∧ port y x = some (1-t) := by
  have h : 0 < ‖x‖^2 + ‖y‖^2 := by
    rcases a with b|b
    · have := norm_pos_iff.mpr b
      positivity
    have := norm_pos_iff.mpr b
    positivity
  refine ⟨_,⟨div_nonneg (sq_nonneg _) h.le,(div_le_one h).mpr
    (le_add_of_nonneg_right (sq_nonneg _))⟩,?_,?_⟩
  · rw [port,ite_eq_right h.ne']
  rw [port,add_comm (‖y‖^2),ite_eq_right h.ne']
  congr 1
  field_simp
  ring

end
end Theory.Giant.Sea.Height
