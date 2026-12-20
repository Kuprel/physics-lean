import math.ModeClocks
import math.BosonLevels

/-!
# Free bosonic quantization of the separated scalar modes

Occupation numbers add energies and signed charges. The two flows
are defined on the whole square-summable space. Saturation can be
tested without requiring a vector in either generator domain.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open DiagonalEnergy Finsupp

abbrev Occupation := Label →₀ ℕ
abbrev Fock := Space Occupation

def total (x : Occupation) := weight energy x
def spin (x : Occupation) := weight charge x

def time := BosonLevels.flow total
def rotation : Stone.Flow Fock where
  U := FockMotion.flow (fun x => (spin x:ℝ))
  zero := FockMotion.zero_time _
  add := FockMotion.add_time _
  strong := FockMotion.strong_continuity _

def fixed (v : Fock) := ∀ t, time.U t v = rotation.U t v

theorem one_mode (i : Label) :
    total (single i 1) = energy i ∧ spin (single i 1) = charge i := by
  simp [total,spin,weight_single]

theorem difference (x : Occupation) :
    (total x:ℤ) - spin x = ∑ i ∈ x.support, (x i:ℤ) * ((energy i:ℤ) - charge i) := by
  simp only [total,spin,weight_apply,Finsupp.sum,Nat.cast_sum,Nat.cast_mul,nsmul_eq_mul,
    mul_sub,Finset.sum_sub_distrib,Nat.cast_id]

theorem total_bound (x : Occupation) : spin x ≤ (total x:ℤ) := by
  rw [← sub_nonneg,difference]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (sub_nonneg.mpr (signed i))

theorem total_saturated (x : Occupation) :
    spin x = (total x:ℤ) ↔ ∀ i ∈ x.support, i ∈ Set.range primary := by
  rw [eq_comm,← sub_eq_zero,difference,Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (by positivity) (sub_nonneg.mpr (signed i)))]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have h : (x i:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  rw [mul_eq_zero,or_iff_right h,sub_eq_zero,← saturated,eq_comm]

theorem phase_eq (a t : ℝ) : QuantumField.phase (t * -a) = AdSNormal.phase a t := by
  rw [QuantumField.phase,AdSNormal.phase,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  ring

theorem fixed_iff_support (v : Fock) :
    fixed v ↔ ∀ x, v x ≠ 0 → ∀ i ∈ x.support, i ∈ Set.range primary := by
  have t (s : ℝ) (x : Occupation) : time.U s v x = AdSNormal.phase (total x) s * v x := by
    rw [← phase_eq]
    rfl
  have r (s : ℝ) (x : Occupation) : rotation.U s v x = AdSNormal.phase (spin x) s * v x := by
    rw [← phase_eq]
    rfl
  constructor
  · intro h x e
    apply (total_saturated x).mp
    have a : (spin x:ℝ) = total x := by
      apply phase_faithful
      intro s
      apply mul_right_cancel₀ e
      rw [← t,← r,h s]
    exact_mod_cast a
  intro h s
  apply lp.ext
  funext x
  rw [t,r]
  by_cases e : v x = 0
  · rw [e,mul_zero,mul_zero]
  rw [(total_saturated x).mpr (h x e),Int.cast_natCast]

end
end Theory.KaluzaKlein
