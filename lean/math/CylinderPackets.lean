import math.CylinderHarmonics
import math.AdSCylinderSum

/-!
# Independent bulk and boundary wave packets

The free boundary constituent has angular modes alone. The bulk packet
uses a separate radial index, with coefficients fixed by the integrated
Klein–Gordon norm. Both families extend to the center of the ball after
removing the lowest time power.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open AdSFive
open scoped ComplexConjugate InnerProductSpace

structure Site where
  z : ℂ
  inside : ‖z‖ < 1
  pole : Sphere

def ratio (s t : Site) := conj s.z * t.z

theorem ratio_lt (s t : Site) : ‖ratio s t‖ < 1 := by
  rw [ratio, norm_mul, Complex.norm_conj]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) s.inside t.inside.le

def kernel (s t : Site) : ℂ := (1-2*ratio s t*cosine s.pole t.pole + ratio s t ^ 2)⁻¹

theorem free_reduced (s t : Site) :
    HasSum (fun l : ℕ => ratio s t ^ l * (wave l s.pole t.pole:ℂ)) (kernel s t) := by
  by_cases h : ratio s t = 0
  · rw [kernel, h]
    simp only [mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one]
    refine (hasSum_ite_eq 0 (1:ℂ)).congr_fun ?_
    intro i
    by_cases hi : i = 0
    · subst i; simp [wave, zonal]
    · simp [hi, zero_pow hi]
  have e := (free_series (ratio_lt s t) (cosine_bound s.pole t.pole)).mul_left (ratio s t)⁻¹
  rw [propagator, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ h, one_mul] at e
  refine e.congr_fun ?_
  intro l
  rw [pow_succ', ← mul_assoc (ratio s t)⁻¹, inv_mul_cancel_left₀ h]
  rfl

theorem strength_primary (p : ℕ) : strength p 0 0 = 1 := by
  rw [strength, div_self (kg_pos _ _ _).ne']

theorem bulk_reduced (p : ℕ) (s t : Site) :
    HasSum (fun nl : ℕ × ℕ => (strength p nl.1 nl.2:ℂ) *
      (((nl.2:ℂ)+1) * wave nl.2 s.pole t.pole) * ratio s t ^ (2*nl.1+nl.2))
      (kernel s t ^ (p+2)) := by
  by_cases h : ratio s t = 0
  · rw [kernel, h]
    simp only [mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one, one_pow]
    refine (hasSum_ite_eq (0,0) (1:ℂ)).congr_fun ?_
    rintro ⟨n,l⟩
    by_cases hi : (n,l) = ((0:ℕ), (0:ℕ))
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
      simp [strength_primary, wave, zonal]
    · have hn : 2*n+l ≠ 0 := by simp only [Prod.mk.injEq] at hi; omega
      dsimp only
      rw [zero_pow hn, mul_zero, ite_eq_right hi]
  have hn := pow_ne_zero (p+2) h
  have e := (hasSum_response p (ratio_lt s t) (cosine_bound s.pole t.pole)).mul_left
    ((ratio s t ^ (p+2))⁻¹)
  rw [twoPoint, propagator, div_eq_mul_inv, mul_pow, inv_mul_cancel_left₀ hn] at e
  refine e.congr_fun ?_
  intro nl
  dsimp only [coefficient, energy, wave]
  rw [pow_add _ (2*nl.1+nl.2), ← mul_assoc _ (ratio s t ^ (2*nl.1+nl.2)),
    mul_comm _ (ratio s t ^ (p+2)), inv_mul_cancel_left₀ hn]

abbrev Modes (I : Type) := lp (fun _ : I => Angular) 2

theorem packet_mem {I : Type} {f : I → Angular} {c : ℂ}
    (h : HasSum (fun i => ⟪f i, f i⟫_ℂ) c) : Memℓp f 2 := by
  have h' : Summable (fun i => ‖f i‖^2) := by
    apply (h.mapL Complex.reCLM).summable.congr
    intro i
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (f i)
  simpa using (memℓp_gen_iff (f := f) (p := 2) (by norm_num)).mpr (by simpa using h')

def freeCoeff (s : Site) (l : ℕ) : Angular :=
  (s.z^l * (Real.sqrt ((l:ℝ)+1):ℂ)) • axis l s.pole

def bulkCoeff (p : ℕ) (s : Site) (nl : ℕ × ℕ) : Angular :=
  (s.z^(2*nl.1+nl.2) * (Real.sqrt (strength p nl.1 nl.2):ℂ) * ((nl.2:ℂ)+1)) •
    axis nl.2 s.pole

theorem free_pair (s t : Site) :
    HasSum (fun l => ⟪freeCoeff s l, freeCoeff t l⟫_ℂ) (kernel s t) := by
  refine (free_reduced s t).congr_fun ?_
  intro l
  have h : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have he : (Real.sqrt ((l:ℝ)+1):ℂ)^2 = (l:ℂ)+1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [freeCoeff, freeCoeff, inner_smul_left, inner_smul_right, axis_inner, ite_eq_left rfl]
  simp only [map_mul, map_pow, Complex.conj_ofReal, ratio, mul_pow]
  field_simp
  linear_combination (conj s.z)^l * t.z^l * (wave l s.pole t.pole:ℂ) * he

theorem bulk_pair (p : ℕ) (s t : Site) :
    HasSum (fun nl => ⟪bulkCoeff p s nl, bulkCoeff p t nl⟫_ℂ) (kernel s t ^ (p+2)) := by
  refine (bulk_reduced p s t).congr_fun ?_
  rintro ⟨n,l⟩
  have h : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have he : (Real.sqrt (strength p n l):ℂ)^2 = (strength p n l:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (strength_pos p n l).le]
  dsimp only [bulkCoeff]
  rw [inner_smul_left, inner_smul_right, axis_inner, ite_eq_left rfl]
  simp only [map_mul, map_pow, map_add, map_natCast, map_one, Complex.conj_ofReal, ratio, mul_pow]
  field_simp
  linear_combination (conj s.z)^(2*n+l) * t.z^(2*n+l) *
    (wave l s.pole t.pole:ℂ) * he

def free (s : Site) : Modes ℕ := ⟨freeCoeff s, packet_mem (free_pair s s)⟩

def bulk (p : ℕ) (s : Site) : Modes (ℕ × ℕ) :=
  ⟨bulkCoeff p s, packet_mem (bulk_pair p s s)⟩

theorem free_inner (s t : Site) : ⟪free s, free t⟫_ℂ = kernel s t :=
  (lp.hasSum_inner (free s) (free t)).unique (free_pair s t)

theorem bulk_inner (p : ℕ) (s t : Site) :
    ⟪bulk p s, bulk p t⟫_ℂ = kernel s t ^ (p+2) :=
  (lp.hasSum_inner (bulk p s) (bulk p t)).unique (bulk_pair p s t)

end
end Theory.Cylinder
