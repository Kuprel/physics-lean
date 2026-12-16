import FromAxioms.PacketDomain

/-!
# The force term as a quadratic form

Differentiate Vψ only once. The integration by parts needs decay of
the packets and the growth estimates on V and its first derivative.
No polynomial bounds on higher derivatives of V are assumed.
-/
namespace FromAxioms.PotentialForm
noncomputable section
open ForceVariance MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff

open PacketOperators PacketDomain
variable {V : Space → ℝ} {B L : ℝ}

def form (V : Space → ℝ) (f g : Packet) := ∫ x, conj (f x) * interaction V g x

theorem symmetric (V : Space → ℝ) (f g : Packet) :
    conj (form V f g) = form V g f := by
  rw [form, form, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [interaction]
  ring

theorem shift_X (V : Space → ℝ) (j : Fin 3) (f g : Packet) :
    form V f (X j g) = form V (X j f) g := by
  rw [form, form]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [interaction, X_apply, map_mul, Complex.conj_ofReal]
  ring

theorem integrable (h : Regular V B L) (f g : Packet) :
    Integrable (fun x => conj (f x) * interaction V g x) := by
  have hi := ((g.integrable (μ := volume)).norm.const_mul ‖V 0‖).add
    ((g.integrable_pow_mul volume 1).const_mul B)
  have hv := h.smooth.continuous
  refine (hi.const_mul (SchwartzMap.seminorm ℝ 0 0 f)).mono' (by unfold interaction; fun_prop) ?_
  filter_upwards with x
  simp only [interaction, norm_mul, RCLike.norm_conj, Complex.norm_real, Pi.add_apply,
    pow_one, ← mul_assoc B, ← add_mul]
  exact mul_le_mul (f.norm_le_seminorm ℝ x)
    (mul_le_mul_of_nonneg_right (h.growth x) (norm_nonneg _)) (by positivity)
    ((norm_nonneg _).trans (f.norm_le_seminorm ℝ x))

theorem force_component (h : Regular V B L) (j : Fin 3) (x : Space) :
    fderiv ℝ V x (e j) = -(force V x) j := by
  rw [(h.diff x).hasGradientAt.hasFDerivAt.fderiv]
  change ⟪gradient V x, e j⟫ = _
  rw [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp [force]

theorem product (h : Regular V B L) (ψ : Packet) (j : Fin 3) (x : Space) :
    conj (ψ x) * fderiv ℝ (interaction V ψ) x (e j) =
      conj (ψ x) * interaction V (∂_{e j} ψ) x -
        (↑((density ψ x • force V x) j) : ℂ) := by
  have he := (Complex.ofRealCLM.hasFDerivAt.comp x (h.diff x).hasFDerivAt).mul
    (ψ.differentiable x).hasFDerivAt
  have hv : interaction V ψ = (Complex.ofRealCLM ∘ V) * ⇑ψ := rfl
  rw [hv, he.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_apply,
    force_component h, interaction, lineDerivOp_apply_eq_fderiv, density, PiLp.smul_apply]
  push_cast
  linear_combination -((force V x) j : ℂ) * Complex.conj_mul' (ψ x)

theorem balance (h : Regular V B L) (ψ : Packet) (j : Fin 3) :
    form V ψ (∂_{e j} ψ) - ↑((mean (density ψ) (force V)) j) =
      -form V (∂_{e j} ψ) ψ := by
  let W (x : Space) := density ψ x • force V x
  let q : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hw : Integrable (fun x => q (W x)) := q.integrable_comp (weighted h ψ)
  have ht : Differentiable ℝ (interaction V ψ) :=
    (Complex.ofRealCLM.differentiable.comp h.diff).mul ψ.differentiable
  have hd : Integrable (fun x => conj (ψ x) * fderiv ℝ (interaction V ψ) x (e j)) := by
    simp_rw [product h]
    exact (integrable h ψ _).sub hw
  have he := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (f := ⇑ψ) (g := interaction V ψ) (v := e j) (B := sesqui)
    (integrable h (∂_{e j} ψ) ψ) hd (integrable h ψ ψ)
    (fun x _ => ψ.differentiable x) (fun x _ => ht x)
  change (∫ x, conj (ψ x) * fderiv ℝ (interaction V ψ) x (e j)) =
    -form V (∂_{e j} ψ) ψ at he
  have hs (x : Space) : conj (ψ x) * fderiv ℝ (interaction V ψ) x (e j) =
      conj (ψ x) * interaction V (∂_{e j} ψ) x - q (W x) := product h ψ j x
  simp_rw [hs] at he
  rw [integral_sub (integrable h ψ _) hw, q.integral_comp_comm (weighted h ψ)] at he
  exact he

theorem force_identity (h : Regular V B L) (ψ : Packet) (j : Fin 3) :
    form V ψ (P j ψ) - form V (P j ψ) ψ =
      -Complex.I * ↑((mean (density ψ) (force V)) j) := by
  have hr : form V ψ (P j ψ) = -Complex.I * form V ψ (∂_{e j} ψ) := by
    rw [form, form, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [interaction, P_apply]
    ring
  have hl : form V (P j ψ) ψ = Complex.I * form V (∂_{e j} ψ) ψ := by
    rw [form, form, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [P_apply, map_mul, map_neg, Complex.conj_I]
    ring
  rw [hr, hl]
  linear_combination -Complex.I * balance h ψ j

end
end FromAxioms.PotentialForm
