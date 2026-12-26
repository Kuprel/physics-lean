import math.D3Sections
import math.PhotonMoments

/-!
# The exact one-brane angular spectrum

Extract coefficients by averaging over one turn. Negative angular
momentum and charges above the flux are absent. Each remaining
eigenspace has one basis wave, including the constant.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open PhotonMoments MeasureTheory Set
open scoped ComplexConjugate

def fourier (f : ℂ → ℂ) (k : ℤ) := ∫ t in Ioo (0:ℝ) 1, conj (harmonic k t) * f (harmonic 1 t)

theorem harmonic_power (j : ℕ) (t : ℝ) : harmonic 1 t ^ j = harmonic j t := by
  unfold PhotonMoments.harmonic
  rw [← Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

theorem fourier_power (j : ℕ) (k : ℤ) :
    fourier (fun z => z^j) k = if (j:ℤ) = k then 1 else 0 := by
  simp only [fourier,harmonic_power,pair,angular,sub_eq_zero]

theorem harmonic_int (j : ℤ) : IntegrableOn (harmonic j) (Ioo (0:ℝ) 1) := by
  have h : Continuous (harmonic j) := by unfold PhotonMoments.harmonic; fun_prop
  exact (h.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

variable {N : ℕ}

theorem fourier_sum (a : Fin (N+1) → ℂ) (k : ℤ) :
    fourier (express a) k = ∑ i, if (i.val:ℤ) = k then a i else 0 := by
  have d (t : ℝ) : conj (harmonic k t) * express a (harmonic 1 t) =
      ∑ j, a j * harmonic ((j.val:ℤ)-k) t := by
    rw [express,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [harmonic_power,mul_left_comm,pair]
  simp only [fourier,d]
  rw [integral_finsetSum _ (fun i _ => (harmonic_int _).const_mul (a i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,angular]
  simp [sub_eq_zero,mul_ite]

theorem extract (a : Fin (N+1) → ℂ) (i : Fin (N+1)) : fourier (express a) i.val = a i := by
  rw [fourier_sum]
  simp [Fin.val_inj]

theorem independent : Function.Injective (express (N := N)) := by
  intro a b e
  funext i
  rw [← extract a i,← extract b i,e]

def HasCharge (f : ℂ → ℂ) (k : ℤ) :=
  ∀ z t, f (z * harmonic 1 t) = harmonic k t * f z

theorem pure (j : ℕ) : HasCharge (fun z => z^j) j := by
  intro z t
  dsimp only
  rw [mul_pow,harmonic_power,mul_comm]

theorem eigen_coefficient {f : ℂ → ℂ} {k : ℤ} (h : HasCharge f k) (j : ℤ) :
    fourier f j = if k = j then f 1 else 0 := by
  have s (t : ℝ) : f (harmonic 1 t) = harmonic k t * f 1 := by simpa only [one_mul] using h 1 t
  rw [fourier]
  simp_rw [s,← mul_assoc,pair]
  rw [integral_mul_const,angular]
  simp [sub_eq_zero,ite_mul]

theorem simple {f : ℂ → ℂ} (h : Quantized N f) (j : Fin (N+1))
    (q : HasCharge f j.val) (z : ℂ) : f z = f 1 * z^j.val := by
  obtain ⟨a,rfl⟩ := wavefunctions.mp h
  have s (i : Fin (N+1)) : a i = if j = i then express a 1 else 0 := by
    rw [← extract a i,eigen_coefficient q]
    simp [Fin.val_inj]
  conv_lhs => rw [express]
  simp only [s,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem charges (N : ℕ) (k : ℤ) :
    (∃ f : ℂ → ℂ, Quantized N f ∧ f ≠ 0 ∧ HasCharge f k) ↔ 0 ≤ k ∧ k ≤ N := by
  constructor
  · rintro ⟨f,h,hn,hk⟩
    obtain ⟨a,rfl⟩ := wavefunctions.mp h
    by_contra! e
    have z (i : Fin (N+1)) : a i = 0 := by
      rw [← extract a i,eigen_coefficient hk,ite_eq_right (by omega)]
    exact hn (by ext; simp [express,z])
  rintro ⟨h,l⟩
  refine ⟨fun z => z^k.toNat,power_allowed (by omega),?_,?_⟩
  · intro e
    simpa using congrFun e 1
  simpa only [Int.toNat_of_nonneg h] using pure k.toNat

theorem exclusion (N j : ℕ) : Quantized N (fun z => z^j) ↔ j ≤ N := by
  refine ⟨fun h => ?_,power_allowed⟩
  have e : (fun z : ℂ => z^j) ≠ 0 := by
    intro g
    simpa using congrFun g 1
  exact_mod_cast ((charges N j).mp ⟨_,h,e,pure j⟩).2

end
end Theory.Giant
