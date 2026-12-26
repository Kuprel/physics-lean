import math.MassiveSpinorField
import physics.MassiveScalar

/-!
# The charged massive spinor field and the spacelike exchange test

The field annihilates a particle and creates an antiparticle. Its adjoint
does the reverse. The test uses one entry of the upper/lower block, which
is a multiple of the identity after summing over the two spin states.
The resulting scalar functions, like `MassiveScalar.D`, are extended by
zero away from spacelike separation. Locality here means the vacuum test
`PremiseLinks.Microcausal` for this contraction.
-/
namespace Theory.MassiveSpinorField
noncomputable section
open Filter Topology SpinStatistics PremiseLinks MassiveModes MassiveSpinors SpinorPackets
open ChargedExterior
open scoped ComplexConjugate

variable {m ε : ℝ}

def value (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (ζ r : ℝ) (i : Fin 2) : ℂ :=
  (vacuum (field hm he κ lam 0 (.inl i) (fieldStar hm he κ lam r (.inr i) 1)) +
    ζ * vacuum (fieldStar hm he κ lam r (.inr i) (field hm he κ lam 0 (.inl i) 1))) /
    MassiveScalar.normFactor

def D (m : ℝ) (x : Event) := (m:ℂ) * MassiveScalar.D m x

theorem nonzero (hm : 0 < m) {x : Event} (hx : 0 < interval x) : D m x ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') (MassiveScalar.nonzero m hx)

theorem invariant (m : ℝ) (Λ : SpinFrame.Frame) (hΛ : IsFrameChange Λ) (x : Event) :
    D m (Λ.mulVec x) = D m x := by rw [D,D,MassiveScalar.invariant m Λ hΛ]

def regulated (hm : 0 < m) (κ lam : ℂ) (ζ : ℝ) (i : Fin 2) (x : Event) (ε : ℝ) :=
  if he : 0 < ε then value hm he κ lam ζ (Real.sqrt (interval x)) i else 0

theorem reduction (hm : 0 < m) (κ lam : ℂ) (ζ : ℝ) (i : Fin 2) (x : Event) (ε : ℝ) :
    regulated hm κ lam ζ i x ε = (m:ℂ) * MassiveScalar.regulated m κ lam (-ζ) x ε := by
  unfold regulated MassiveScalar.regulated
  split_ifs with he
  · rw [value, (orderings hm he κ lam _ i).1, (orderings hm he κ lam _ i).2,
      ScalarField.value_eq, MassiveScalar.packet_inner, MassiveScalar.packet_inner,
      zero_sub, sub_zero, MassiveScalar.normFactor]
    push_cast
    ring
  · rw [mul_zero]

theorem limit (hm : 0 < m) (κ lam : ℂ) (ζ : ℝ) (i : Fin 2) {x : Event} (hx : 0 < interval x) :
    Tendsto (regulated hm κ lam ζ i x) (𝓝[>] 0)
      (𝓝 (((‖κ‖ ^ 2 : ℝ) : ℂ) * D m x + ((ζ * -1 * ‖lam‖ ^ 2 : ℝ) : ℂ) * D m (-x))) := by
  have ht := (MassiveScalar.limit m κ lam (-ζ) hx).const_mul (m:ℂ)
  rw [show regulated hm κ lam ζ i x =
    fun ε => (m:ℂ) * MassiveScalar.regulated m κ lam (-ζ) x ε from funext (reduction hm κ lam ζ i x)]
  convert ht using 2
  unfold D
  push_cast
  ring

def C (hm : 0 < m) (κ lam : ℂ) (ζ : ℝ) (i : Fin 2) (x : Event) :=
  if 0 < interval x then limUnder (𝓝[>] (0:ℝ)) (regulated hm κ lam ζ i x) else 0

theorem given_field (hm : 0 < m) (κ lam : ℂ) (hw : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ) (i : Fin 2) :
    GivenField (C hm κ lam ζ i) (D m) κ lam (-1) ζ := by
  refine ⟨hw, fun x => ?_, ?_⟩
  · by_cases hx : 0 < interval x
    · rw [C, ite_eq_left hx, (limit hm κ lam ζ i hx).limUnder_eq]
    · simp [C,D,MassiveScalar.D,interval_neg,hx]
  · have h : 0 < interval ![0,1,0,0] := by simp [interval]
    exact ⟨_,h,nonzero hm h⟩

theorem locality_iff (hm : 0 < m) (κ lam : ℂ) (hw : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ)
    (hs : ζ = 1 ∨ ζ = -1) (i : Fin 2) :
    Microcausal (C hm κ lam ζ i) ↔ ζ = 1 ∧ ‖κ‖ = ‖lam‖ := by
  have hf := given_field hm κ lam hw ζ i
  constructor
  · intro h
    simpa using statistics_from_microcausality _ _ _ _ _ _ h hf
      (fun Λ hΛ _ _ => invariant m Λ hΛ) (Or.inr rfl) hs
  · rintro ⟨rfl, he⟩ x _
    rw [hf.form, he, D, D, MassiveScalar.even]
    simp

end
end Theory.MassiveSpinorField
