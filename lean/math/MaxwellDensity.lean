import math.LorenzCauchy

/-!
# The Maxwell action with sources in Minkowski space

Use the (+,−,−,−) frame. Polarize the kinetic term before integration
so its dependence on a perturbation is explicit. On a single field the
density is the negative quarter of the invariant used in the metric
variation, minus the source coupling.
-/

namespace Theory.Electrodynamics.Action
noncomputable section
open MaxwellPotential Retarded LightSheets Poynting MeasureTheory
open scoped ContDiff

def sign (i : Fin 4) : ℝ := if i = 0 then 1 else -1

def derivativeSlot (A : Covector) (i k : Fin 4) := dir (base i) (component A (base k))

def field (A : Covector) (i k : Fin 4) := strength A (base i) (base k)

def kinetic (A H : Covector) (x : Event) :=
  ∑ k, ∑ i, sign k * sign i * field A i k x * derivativeSlot H i k x

def coupling (J H : Covector) (x : Event) :=
  ∑ k, sign k * J x (base k) * H x (base k)

def density (J A : Covector) (x : Event) :=
  -kinetic A A x / 2 - coupling J A x

def variation (J A H : Covector) (x : Event) :=
  -kinetic A H x - coupling J H x

def change (J A H : Covector) (t : ℝ) :=
  ∫ x, density J (A + t • H) x - density J A x

variable {J A H : Covector}

theorem antisymm (A : Covector) (i k) : field A k i = -field A i k := by
  rw [field,field,strength,strength,neg_sub]

theorem contracted (A H : Covector) (x : Event) :
    (∑ k, ∑ i, sign k * sign i * field A i k x * field H i k x) =
      2 * kinetic A H x := by
  have d i k : field H i k x = derivativeSlot H i k x - derivativeSlot H k i x := rfl
  have e : (∑ k, ∑ i, sign k * sign i * field A i k x * derivativeSlot H k i x) =
      -kinetic A H x := by
    rw [Finset.sum_comm,kinetic,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [antisymm A i k,Pi.neg_apply]
    ring
  simp only [d,mul_sub,Finset.sum_sub_distrib,e]
  rw [sub_neg_eq_add,two_mul]
  rfl

theorem symmetric (A H : Covector) (x : Event) : kinetic A H x = kinetic H A x := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← contracted,← contracted]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 600000 in
theorem kinetic_readings (ha : ContDiff ℝ ∞ A) (x : Event) :
    kinetic A A x = square (readings A).2 x - square (readings A).1 x := by
  have e i k : field A i k x = fieldForm (readings A).1 (readings A).2 x i k := by
    rw [field,← readings_form ha,entry]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← contracted]
  simp [e,Fin.sum_univ_four,sign,fieldForm,square,Fin.sum_univ_three]
  ring

theorem density_invariant (J : Covector) (ha : ContDiff ℝ ∞ A) (x : Event) :
    density J A x =
      -Maxwell.invariant Horizon.eta (fieldForm (readings A).1 (readings A).2 x) / 4 -
        coupling J A x := by
  rw [field_invariant,density,kinetic_readings ha]
  ring

theorem derivative_add (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H)
    (i k) (x) (t : ℝ) :
    derivativeSlot (A+t • H) i k x = derivativeSlot A i k x + t * derivativeSlot H i k x := by
  have he : component (A+t • H) (base k) =
      component A (base k) + t • component H (base k) := rfl
  simp only [derivativeSlot,he,dir,fderiv_add ((smooth_component ha _).differentiable (by simp) x)
    (((smooth_component hh _).differentiable (by simp) x).const_smul t),
    fderiv_const_smul ((smooth_component hh _).differentiable (by simp) x),
    add_apply,smul_apply,smul_eq_mul]

theorem kinetic_add (A : Covector) {B : Covector} (hb : ContDiff ℝ ∞ B)
    (hh : ContDiff ℝ ∞ H) (x) (t : ℝ) :
    kinetic A (B+t • H) x = kinetic A B x + t * kinetic A H x := by
  simp only [kinetic,derivative_add hb hh,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem coupling_add (J A H : Covector) (x) (t : ℝ) :
    coupling J (A+t • H) x = coupling J A x + t * coupling J H x := by
  simp only [coupling,Pi.add_apply,Pi.smul_apply,smul_apply,add_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem increment (J : Covector) (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H)
    (x) (t : ℝ) :
    density J (A+t • H) x - density J A x =
      t * variation J A H x + (-(t^2)/2) * kinetic H H x := by
  rw [density,density,coupling_add,kinetic_add _ ha hh,symmetric _ A,kinetic_add A ha hh,
    symmetric (A+t • H) H,kinetic_add H ha hh,symmetric H A,variation]
  ring

end
end Theory.Electrodynamics.Action
