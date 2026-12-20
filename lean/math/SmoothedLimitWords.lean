import math.SmoothedLimitIntegral
import math.SmoothedLimitPolynomial
import math.SpatialScattering

/-!
# Separated words whose probes are time slices of a smooth source

A slice letter inserts the spatially smeared probe of a source at one fixed time,
with one imaginary-time step on either side. Every such word starts with a step,
so it lies in the range of the step operator with an explicit norm bound that
does not depend on the quantum system.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary WightmanDomain SpatialSource MeasureTheory Polynomial
open scoped InnerProductSpace

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The spatial size of a time slice of the source. -/
abbrev slab (J : Source X) (u : ℝ) : ℝ := cost J (fun _ => 1) u

theorem slab_nonneg (J : Source X) (u : ℝ) : 0 ≤ slab J u :=
  integral_nonneg fun x => by simp

/-- A bound for a word with slice letters, independent of the quantum system. -/
def wordWeight (J : Source X) : List (Option ℝ) → ℝ
  | [] => 1
  | none :: w => wordWeight J w
  | some u :: w => slab J u * wordWeight J w

theorem wordWeight_nonneg (J : Source X) : ∀ w, 0 ≤ wordWeight J w
  | [] => zero_le_one
  | none :: w => wordWeight_nonneg J w
  | some u :: w => mul_nonneg (slab_nonneg J u) (wordWeight_nonneg J w)

/-- A bound for a superposition of slice words. -/
def packetWeight (J : Source X) (p : Words (Option ℝ)) : ℝ := p.sum fun w c => ‖c‖ * wordWeight J w

theorem packetWeight_nonneg (J : Source X) (p : Words (Option ℝ)) : 0 ≤ packetWeight J p :=
  Finset.sum_nonneg fun w _ => mul_nonneg (norm_nonneg _) (wordWeight_nonneg J w)

omit [CompleteSpace E] in
theorem combination_le (J : Source X) (f : List (Option ℝ) → E) (h : ∀ w, ‖f w‖ ≤ wordWeight J w)
    (p : Words (Option ℝ)) : ‖Finsupp.linearCombination ℂ f p‖ ≤ packetWeight J p := by
  rw [Finsupp.linearCombination_apply, packetWeight, Finsupp.sum, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h w) (norm_nonneg _)

namespace Sample
variable (M : Sample X E) (J : Source X)

/-- A blank step, or the slice of the source at time `u` between two steps. -/
def sletter : Option ℝ → E →L[ℂ] E
  | none => M.T
  | some u => M.T ∘L (smear J M.A u ∘L M.T)

def sstate : List (Option ℝ) → E := word (fun a => M.sletter J a) M.Ω

def svector : Words (Option ℝ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ (M.sstate J)

/-- The vector before the outermost step of a slice word. -/
def spre : List (Option ℝ) → E
  | [] => M.Ω
  | none :: w => M.sstate J w
  | some u :: w => smear J M.A u (M.T (M.sstate J w))

def spreVector : Words (Option ℝ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ (M.spre J)

theorem sstate_cons (a : Option ℝ) (w : List (Option ℝ)) :
    M.sstate J (a :: w) = M.sletter J a (M.sstate J w) := rfl

theorem svector_ket (w : List (Option ℝ)) : M.svector J (ket w) = M.sstate J w := by
  simp [svector, ket, Finsupp.linearCombination_single]

theorem svector_prepend (a : Option ℝ) (p : Words (Option ℝ)) :
    M.svector J (prepend a p) = M.sletter J a (M.svector J p) := by
  induction p using WightmanDomain.induction with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | smul c p hp => simp only [map_smul, hp]
  | word w => rw [prepend_ket, M.svector_ket, M.svector_ket, sstate_cons]

theorem svector_vacuum : M.svector J (ket []) = M.Ω := M.svector_ket J []

theorem svector_pow (n : ℕ) (p : Words (Option ℝ)) :
    M.svector J (((prepend none : Module.End ℂ (Words (Option ℝ))) ^ n) p) =
      (M.T ^ n) (M.svector J p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, M.svector_prepend, ih, pow_succ', mul_apply_eq_comp]
    rfl

/-- A polynomial in the step acts on slice superpositions by prepending blanks. -/
theorem svector_aeval (q : ℂ[X]) (p : Words (Option ℝ)) :
    M.svector J (aeval (prepend none : Module.End ℂ (Words (Option ℝ))) q p) =
      aeval M.T q (M.svector J p) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, LinearMap.add_apply, add_apply, hq, hr]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, mul_apply_eq_comp, map_smul, M.svector_pow,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, LinearMap.smul_apply,
      Module.End.one_apply]

theorem svector_poly (q : ℂ[X]) (p : Words (Option ℝ)) :
    M.svector J (aeval (prepend none : Module.End ℂ (Words (Option ℝ))) q p) =
      M.cc (poly q) (M.svector J p) := by
  rw [M.svector_aeval, M.aeval_step]

theorem sstate_pre : ∀ w, M.sstate J w = M.T (M.spre J w)
  | [] => M.fixed.symm
  | none :: _ => rfl
  | some _ :: _ => rfl

theorem svector_pre (p : Words (Option ℝ)) : M.svector J p = M.T (M.spreVector J p) := by
  induction p using WightmanDomain.induction with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | smul c p hp => simp only [map_smul, hp]
  | word w =>
    rw [M.svector_ket, M.sstate_pre]
    simp [spreVector, ket, Finsupp.linearCombination_single]

variable [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]

theorem smear_norm (u : ℝ) : ‖smear J M.A u‖ ≤ slab J u :=
  smear_bound J M.contraction u

theorem smear_apply_le (u : ℝ) (x : E) : ‖smear J M.A u x‖ ≤ slab J u * ‖x‖ :=
  ((smear J M.A u).le_opNorm x).trans (mul_le_mul_of_nonneg_right (M.smear_norm J u) (norm_nonneg _))

theorem sstate_le : ∀ w, ‖M.sstate J w‖ ≤ wordWeight J w
  | [] => M.normalized.le
  | none :: w => (M.step_le _).trans (sstate_le w)
  | some u :: w => by
    change ‖M.T (smear J M.A u (M.T (M.sstate J w)))‖ ≤ slab J u * wordWeight J w
    refine (M.step_le _).trans ((M.smear_apply_le J u _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((M.step_le _).trans (sstate_le w)) (slab_nonneg J u)

theorem spre_le : ∀ w, ‖M.spre J w‖ ≤ wordWeight J w
  | [] => M.normalized.le
  | none :: w => M.sstate_le J w
  | some u :: w => by
    change ‖smear J M.A u (M.T (M.sstate J w))‖ ≤ slab J u * wordWeight J w
    refine (M.smear_apply_le J u _).trans ?_
    exact mul_le_mul_of_nonneg_left ((M.step_le _).trans (M.sstate_le J w)) (slab_nonneg J u)

theorem svector_le (p : Words (Option ℝ)) : ‖M.svector J p‖ ≤ packetWeight J p :=
  combination_le J _ (M.sstate_le J) p

theorem spreVector_le (p : Words (Option ℝ)) : ‖M.spreVector J p‖ ≤ packetWeight J p :=
  combination_le J _ (M.spre_le J) p

end Sample

end
end Theory.EuclideanWord
