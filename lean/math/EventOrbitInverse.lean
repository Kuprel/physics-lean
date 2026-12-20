import math.EventOrbitSpectrum
import math.EventShadow

/-!
# A frame-independent prediction for the shadow

Use only the two positive roots of the tidal characteristic
polynomial. The unit of the clock drops out of the angular prediction.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix Real Set

def InFrame (K : Mat) (C : Circle) :=
  ∃ Q : Mat, Q * Qᵀ = 1 ∧ K = Qᵀ * diagonal C.a C.b * Q

def compressions (K : Mat) := {x : ℝ | 0 < x ∧ K.charpoly.eval x = 0}
def weak (K : Mat) := sInf (compressions K)
def strong (K : Mat) := sSup (compressions K)
def ratio (K : Mat) := weak K / strong K

def hovering (q : ℝ) := (1-q)^2*(1+2*q)
def orbiting (q : ℝ) := 3*(1-q)^2/(3-3*q+q^2)
def compactness (K : Mat) := (1-ratio K)/3
def distance (K : Mat) := √(compactness K / weak K)
def mass (K : Mat) := compactness K * distance K
def area (K : Mat) := 16*π*(mass K)^2

theorem rotate (K Q : Mat) (h : Q*Qᵀ = 1) :
    (Qᵀ*K*Q).charpoly = K.charpoly := by
  rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,h,one_mul]

theorem compressions_rotate (K Q : Mat) (h : Q*Qᵀ = 1) :
    compressions (Qᵀ*K*Q) = compressions K := by simp only [compressions,rotate K Q h]

theorem scaled_ratio {a b c : ℝ} (h : c ≠ 0) : c*a / (c*b) = a/b :=
  mul_div_mul_left a b h

namespace InFrame
variable {C : Circle} {K : Mat} (h : InFrame K C)
include h

theorem roots : compressions K = {C.a,C.b} := by
  obtain ⟨Q,o,rfl⟩ := h
  rw [compressions_rotate _ _ o]
  ext x
  simp only [compressions,mem_ofPred_eq,diagonal,Matrix.charpoly_diagonal,Fin.prod_univ_three,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,mul_eq_zero,sub_eq_zero,
    mem_insert_iff,mem_singleton_iff]
  have a := C.a_pos
  have b := C.b_pos
  constructor
  · rintro ⟨p,(k|k)|k⟩
    · linarith
    · exact Or.inr k
    · exact Or.inl k
  · rintro (rfl|rfl)
    · exact ⟨a,Or.inr rfl⟩
    · exact ⟨b,Or.inl (Or.inr rfl)⟩

theorem weak_eq : weak K = C.a := by
  rw [weak,h.roots,csInf_pair,inf_eq_left.mpr C.a_lt_b.le]

theorem strong_eq : strong K = C.b := by
  rw [strong,h.roots,csSup_pair,sup_eq_right.mpr C.a_lt_b.le]

theorem ratio_eq : ratio K = C.z := by rw [ratio,h.weak_eq,h.strong_eq,C.quotient]

theorem ratio_range : ratio K ∈ Ioo (0:ℝ) 1 := by
  rw [h.ratio_eq]
  exact ⟨C.hz,C.z_lt⟩

theorem u_eq : compactness K = C.u := by rw [compactness,h.ratio_eq,Circle.z]; ring

theorem distance_eq : distance K = C.r := by
  have hr := C.hr
  have hm := C.hm
  have e : C.u / C.a = C.r^2 := by rw [Circle.u,Circle.a]; field_simp
  rw [distance,h.u_eq,h.weak_eq,e,sqrt_sq C.hr.le]

theorem mass_eq : mass K = C.m := by
  rw [mass,h.u_eq,h.distance_eq,Circle.u,div_mul_cancel₀ _ C.hr.ne']

theorem area_eq : area K = Schwarzschild.sphereArea (2*C.m) := by
  rw [area,h.mass_eq,Schwarzschild.sphere_area]
  ring

theorem stable : 0 ≤ Orbit.second C.m 1 C.momentum C.r ↔ 1/2 ≤ ratio K := by
  rw [C.stable_iff,h.ratio_eq]

theorem light :
    sin (C.radius hover)^2 = hovering (ratio K) ∧
    sin (C.radius C.rider)^2 = orbiting (ratio K) := by
  rw [h.ratio_eq]
  exact ⟨C.hover_radius,C.rider_radius⟩

end InFrame
end
end Theory.EventGeometry.Orbital
