import math.HiggsTerms
import math.GaugeMasses

/-!
# The single radial component of a weak scalar doublet

Every orbit has a unique representative with upper component
zero and lower component real and nonnegative. An explicit SU(2)
matrix suffices for existence. Even the full unitary group cannot
identify two different radii.
-/
namespace Theory.HiggsOrbit
open Matrix WeakDoublet
open scoped ComplexConjugate
noncomputable section

def lengthSq (H : Vec) := HiggsTerms.radiusSq (H 0) (H 1)
def radius (H : Vec) := Real.sqrt (lengthSq H)
def aligned (v h : ℝ) : Vec := vacuum (((v+h)/Real.sqrt 2 : ℝ) : ℂ)

theorem length_cast (H : Vec) : (lengthSq H : ℂ) = star H ⬝ᵥ H := by
  simp only [lengthSq,HiggsTerms.radiusSq,dotProduct,Fin.sum_univ_two,Pi.star_apply,
    Complex.ofReal_add,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,Complex.star_def]
  ring

theorem radius_sq (H : Vec) : radius H ^ 2 = lengthSq H :=
  Real.sq_sqrt (by unfold lengthSq HiggsTerms.radiusSq; positivity)

theorem invariant {U : Mat} (hu : U ∈ unitaryGroup (Fin 2) ℂ) (H : Vec) :
    lengthSq (U *ᵥ H) = lengthSq H := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  apply Complex.ofReal_injective
  rw [length_cast,length_cast,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]

def rotate (a b : ℂ) : Mat := !![b,-a;conj a,conj b]

theorem special {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    rotate a b ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have e : a * conj a + b * conj b = 1 := by
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add,h,Complex.ofReal_one]
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotate,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination e
  · simp [rotate,det_fin_two]
    linear_combination e

theorem align (H : Vec) :
    ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, U *ᵥ H = vacuum (radius H : ℂ) := by
  have hr := radius_sq H
  by_cases hz : radius H = 0
  · rw [hz] at hr ⊢
    unfold lengthSq HiggsTerms.radiusSq at hr
    have hx : H 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖H 1‖])
    have hy : H 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖H 0‖])
    refine ⟨1,one_mem _,?_⟩
    funext i
    fin_cases i <;> simp [vacuum,hx,hy]
  let r := (radius H : ℂ)
  have hn : r ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hs : ‖H 0 / r‖^2 + ‖H 1 / r‖^2 = 1 := by
    rw [norm_div,norm_div,div_pow,div_pow,← add_div,div_eq_iff (by positivity),one_mul]
    rw [show r = _ from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs,hr]
    rfl
  have e : conj (H 0)*H 0 + conj (H 1)*H 1 = r^2 := by
    rw [show r = _ from rfl,← Complex.ofReal_pow,hr,length_cast]
    simp only [dotProduct,Fin.sum_univ_two,Pi.star_apply,Complex.star_def]
  refine ⟨_,special hs,?_⟩
  funext i
  fin_cases i
  · simp [rotate,Matrix.mulVec,dotProduct,Fin.sum_univ_two,vacuum]
    ring
  · rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    change conj (H 0/r)*H 0 + conj (H 1/r)*H 1 = r
    rw [map_div₀,map_div₀,show conj r = r from Complex.conj_ofReal _,div_mul_eq_mul_div,div_mul_eq_mul_div,
      ← add_div,e,sq,mul_div_cancel_right₀ _ hn]

theorem lower_length (v h : ℝ) : lengthSq (aligned v h) = (v+h)^2/2 := by
  simp [aligned,vacuum,lengthSq,HiggsTerms.radiusSq,div_pow,Real.sq_sqrt]
  rw [← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem unitary_gauge (v : ℝ) (H : Vec) :
    ∃! h : ℝ, -v ≤ h ∧ ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, U *ᵥ H = aligned v h := by
  let h := Real.sqrt 2 * radius H - v
  have ht : 0 < Real.sqrt 2 := by positivity
  have hr : 0 ≤ radius H := Real.sqrt_nonneg _
  have he : v+h = Real.sqrt 2 * radius H := by unfold h; ring
  have hl : -v ≤ h := by linarith [mul_nonneg ht.le hr]
  obtain ⟨U,hu,e⟩ := align H
  have eq : U *ᵥ H = aligned v h := by rw [aligned,he,mul_div_cancel_left₀ _ ht.ne',e]
  refine ⟨h,⟨hl,U,hu,eq⟩,?_⟩
  rintro k ⟨hk,V,hv,f⟩
  have t := (invariant (mem_specialUnitaryGroup_iff.mp hv).1 H).trans
    (invariant (mem_specialUnitaryGroup_iff.mp hu).1 H).symm
  rw [f,eq,lower_length,lower_length] at t
  have l := (sq_eq_sq₀ (by linarith : 0 ≤ v+k) (by linarith : 0 ≤ v+h)).mp
    (by linarith : (v+k)^2 = (v+h)^2)
  exact add_left_cancel l

end
end Theory.HiggsOrbit
