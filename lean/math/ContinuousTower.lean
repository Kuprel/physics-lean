import math.ContinuousModes
import math.ContinuousPaths
import math.SchrodingerDomain

/-!
# All integer or half-integer weights, unbounded in both directions
-/
namespace Theory.ContinuousGenerators
open MeasureTheory Filter SpinLittle ContinuousSpin PauliLubanski Matrix
open scoped ContinuousSpin ComplexConjugate Topology InnerProductSpace
noncomputable section
open CircleWeight LightModes
open Complex (I)

open SchrodingerMath

/-- The self-adjoint generator convention is U(t) = exp(−itJ). -/
def weight (s : Bool) (k : ℤ) : ℝ := k - if s then 1/2 else 0

theorem character (s : Bool) (k : ℤ) (t : ℝ) :
    mode (index s k) (root (move 0 0 t)) = Multiplier.phase (weight s k) t := by
  rw [mode_apply]
  change entry (move 0 0 t) ^ index s k = _
  rw [entry_move,← Complex.exp_intCast_mul,Multiplier.phase]
  congr 1
  cases s <;> simp [weight,index] <;> ring

theorem rotation (r : ℝ) (s : Bool) (k : ℤ) (t : ℝ) :
    D r s (move 0 0 t) (LightModes.wave k) =
      Multiplier.phase (weight s k) t • LightModes.wave k := by
  let g := move 0 0 t
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [sample k,D_ae r s g (LightModes.wave k),
    (measurePreserving_mul_left σ (spin g)).quasiMeasurePreserving.ae (sample k)]
      with z hz d e
  change D r s g (LightModes.wave k) z = Multiplier.phase (weight s k) t * LightModes.wave k z
  rw [d,hz,e,CircleWeight.mul,← character,← LightModes.sign]
  simp [g,phase,on_move,mul_assoc]

def HasWeight (r : ℝ) (s : Bool) (j : ℝ) :=
  ∃ f : Fiber, f ≠ 0 ∧ ∀ t : ℝ, D r s (move 0 0 t) f = Multiplier.phase j t • f

theorem occurs (r : ℝ) (s : Bool) (k : ℤ) : HasWeight r s (weight s k) :=
  ⟨_,nonzero k,rotation r s k⟩

theorem tower (r : ℝ) (s : Bool) (M : ℝ) :
    (∃ j, M < j ∧ HasWeight r s j) ∧ (∃ j, j < -M ∧ HasWeight r s j) := by
  obtain ⟨k,hk⟩ := exists_int_gt (M+1)
  obtain ⟨l,hl⟩ := exists_int_lt (-M-1)
  refine ⟨⟨_,?_,occurs r s k⟩,⟨_,?_,occurs r s l⟩⟩ <;> cases s <;> simp [weight] <;> linarith

theorem detected {f : Fiber} (hf : f ≠ 0) : ∃ k, ⟪LightModes.wave k,f⟫_ℂ ≠ 0 := by
  by_contra! e
  have zero (x : Fiber) (hx : x ∈ core) : ⟪x,f⟫_ℂ = 0 := by
    change x ∈ Submodule.span ℂ (Set.range LightModes.wave) at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨k,rfl⟩ := hx; exact e k
    | zero => exact inner_zero_left f
    | add x y _ _ a b => rw [inner_add_left,a,b,zero_add]
    | smul c x _ a => rw [inner_smul_left,a,mul_zero]
  have c : Continuous (fun x : Fiber => ⟪x,f⟫_ℂ) := by fun_prop
  exact hf (inner_self_eq_zero.mp (closure_minimal (t := {x | ⟪x,f⟫_ℂ = 0})
    (fun x => zero x) (isClosed_eq c continuous_const) (dense f)))

theorem phase_injective {j k : ℝ} (h : Multiplier.phase j = Multiplier.phase k) : j = k := by
  have d := Multiplier.phase_rate j 0
  rw [h] at d
  have e := d.unique (Multiplier.phase_rate k 0)
  simpa [Multiplier.phase,Complex.I_ne_zero] using e

theorem weights (r : ℝ) (s : Bool) (j : ℝ) : HasWeight r s j ↔ ∃ k, j = weight s k := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨k,hk⟩ := detected hf
    refine ⟨k,phase_injective ?_⟩
    funext t
    let T : Fiber →ₗᵢ[ℂ] Fiber :=
      ⟨D r s (move 0 0 t),norm_D r s _⟩
    have u := T.inner_map_map (LightModes.wave k) f
    change ⟪D r s (move 0 0 t) (LightModes.wave k),D r s (move 0 0 t) f⟫_ℂ = _ at u
    rw [rotation,h,inner_smul_left,inner_smul_right,← mul_assoc] at u
    have e : conj (Multiplier.phase (weight s k) t) * Multiplier.phase j t = 1 :=
      mul_right_cancel₀ hk (u.trans (one_mul _).symm)
    have z : conj (Multiplier.phase (weight s k) t) * Multiplier.phase (weight s k) t = 1 := by
      rw [Complex.conj_mul',Multiplier.phase_norm]; norm_num
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one z) (e.trans z.symm)
  · rintro ⟨k,rfl⟩
    exact occurs r s k


end
end Theory.ContinuousGenerators
