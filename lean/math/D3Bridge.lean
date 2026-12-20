import math.D3Frame
import math.ScalarCutoff

/-!
# Comparing the three one-particle spectra

The wrapped-brane condition is a separate test on each occupied
scalar harmonic. Intersecting the spectra is a modeling choice.
It removes charge one through the scalar equations and high charges
through holomorphic gluing. No equality of the microscopic operators
is used in this calculation.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open MatrixOscillator KaluzaKlein

def available (N : ℕ) (j : ℤ) :=
  ∃ f : ℂ → ℂ, Quantized N f ∧ f ≠ 0 ∧ HasCharge f j

def common (N p : ℕ) :=
  (∃ i, KaluzaKlein.energy i = p ∧ charge i = (p:ℤ)) ∧ available N p

theorem joint (N p : ℕ) : common N p ↔ 2 ≤ p ∧ p ≤ N := by
  rw [common,available,charges]
  constructor
  · rintro ⟨⟨i,hi,hq⟩,_,h⟩
    obtain ⟨j,rfl⟩ := (saturated i).mp (by rw [hi,hq])
    rw [primary_energy] at hi
    omega
  rintro ⟨h,e⟩
  exact ⟨(unique_saturated p h).exists,by omega⟩

theorem trace_test {N p : ℕ} [NeZero N] (hp : 1 < p) :
    common N p ↔ Slater.single N p ≠ 0 := by
  rw [joint,Ne,Slater.exclusion hp]
  omega

theorem classical_test {N p : ℕ} [NeZero N] (hp : 0 < p) :
    available N p ↔ Expanded N p := by
  have a : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [available,charges,charge_range a]
  norm_cast
  omega

def viable (N : ℕ) (i : Label) := available N (charge i)

theorem restriction (N : ℕ) : sector (viable N) = Capped N := by
  ext x
  change (∀ a, x a ≠ 0 → ∀ i ∈ a.support, i ∈ Set.range primary ∧ viable N i) ↔
    (∀ a, x a ≠ 0 → ∀ i ∈ a.support, i ∈ Set.range primary ∧ allowed N i)
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun i =>
    forall_congr' fun _ => and_congr_right ?_
  rintro ⟨j,rfl⟩
  rw [viable,available,charges,primary_charge,allowed,primary_k]
  omega

theorem spectrum_map (N : ℕ) [NeZero N] :
    ∃ U : sector (viable N) ≃ₗᵢ[ℂ] MatrixSpace N,
      U (vacuum (viable N)) = empty N ∧
      ∀ t x, U ((sectorFlow (viable N)).U t x) = (matrixFlow N).U t (U x) := by
  let e : sector (viable N) ≃ₗᵢ[ℂ] Capped N :=
    LinearIsometryEquiv.ofEq _ _ (restriction N)
  refine ⟨e.trans (toMatrix N),?_,fun t x => ?_⟩
  · exact compare_vacuum N
  exact compare_time t (e x)

end
end Theory.Giant
