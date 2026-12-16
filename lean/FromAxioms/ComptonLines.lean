import FromAxioms.RecoilSpin

/-!
# Both Compton diagrams in the laboratory frame

Use two real transverse polarizations per photon. In the electron
rest frame the mass and initial momentum in each numerator cancel
against the external Dirac equation. The energy in the remaining
slash cancels the corresponding propagator denominator.
-/
namespace FromAxioms.Compton
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate

def initial (m : ℝ) : Four := ![m,0,0,0]
def ray (s c : ℝ) : Four := ![1,s,0,c]
def pol (s c : ℝ) (j : Fin 2) : Four := ![![0,c,0,-s],![0,0,1,0]] j

theorem polarizations {s c : ℝ} (h : s^2+c^2 = 1) (j k : Fin 2) :
    dot (ray s c) (pol s c j) = 0 ∧
    dot (pol s c j) (pol s c k) = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> simp [pol,ray,QED.dot_expand,Forces.vec4_2,Forces.vec4_3] <;>
    (try constructor) <;> nlinarith

theorem cancel {m : ℝ} {a : Four} (ha : a 0 = 0) (j : Fin 2) :
    (slash gam (initial m) + (I*m) • (1 : SpinMatrix)) *ᵥ (slash gam a *ᵥ rest j) = 0 := by
  have h := Soft.slash_anticomm gam Soft.gam_clifford (initial m) a
  have hp : dot (initial m) a = 0 := by simp [initial,QED.dot_expand,ha]
  rw [hp,mul_zero,zero_smul,add_eq_zero_iff_eq_neg] at h
  have he : slash gam (initial m) *ᵥ rest j = (I*m) • rest j := by
    have he := rest_dirac m j
    rw [dirac,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at he
    exact he
  rw [add_mulVec,smul_mulVec,one_mulVec,mulVec_mulVec,h,neg_mulVec,← mulVec_mulVec,he,
    mulVec_smul,neg_add_cancel]

theorem reduce {m w s c : ℝ} (hm : 0 < m) (hw : w ≠ 0) (hc : s^2+c^2 = 1)
    {a : Four} (ha : a 0 = 0) (j : Fin 2) :
    electron m (initial m + w • ray s c) *ᵥ (slash gam a *ᵥ rest j) =
      (-(2*m)⁻¹ : ℝ) • (slash gam (ray s c) *ᵥ (slash gam a *ᵥ rest j)) := by
  have hd : dot (initial m + w • ray s c) (initial m + w • ray s c) + m^2 = -2*m*w := by
    simp [QED.dot_expand,initial,ray,Forces.vec4_2,Forces.vec4_3]
    linear_combination w^2 * hc
  rw [electron,hd,slash_shift,add_right_comm,smul_mulVec,add_mulVec,cancel ha,zero_add,
    smul_mulVec,smul_smul]
  congr 1
  field_simp

def reduced (s c : ℝ) (j a b : Fin 2) : Spinor :=
  (slash gam (pol s c b) *ᵥ (slash gam (ray 0 1) *ᵥ (slash gam (pol 0 1 a) *ᵥ rest j))) +
  (slash gam (pol 0 1 a) *ᵥ (slash gam (ray s c) *ᵥ (slash gam (pol s c b) *ᵥ rest j)))

theorem both {m w v s c : ℝ} (hm : 0 < m) (hw : w ≠ 0) (hv : v ≠ 0) (hc : s^2+c^2 = 1)
    (j a b : Fin 2) (row : Spinor) :
    compton m (initial m) (w • ray 0 1) (v • ray s c) (pol 0 1 a) (pol s c b) (rest j) row =
      (-(2*m)⁻¹ : ℝ) • (row ⬝ᵥ reduced s c j a b) := by
  have ht (x y : ℝ) (i : Fin 2) : pol x y i 0 = 0 := by fin_cases i <;> rfl
  rw [compton,diagrams,sandwich,add_mulVec,sub_eq_add_neg,← neg_smul]
  simp only [← mulVec_mulVec,reduce hm hw (show (0:ℝ)^2+1^2 = 1 by norm_num) (ht 0 1 a),
    reduce hm (neg_ne_zero.mpr hv) hc (ht s c b),mulVec_smul,← smul_add,dotProduct_smul,reduced]


end
end FromAxioms.Compton
