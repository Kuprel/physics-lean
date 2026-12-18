import math.WeylEquivalence

/-!
# The Schrödinger Weyl system

A phase point has coordinates (position displacement, frequency).
The second coordinate uses the Fourier convention with kernel exp(-2πi⟪x,ξ⟫).
-/
namespace Theory.Weyl.Model
open MeasureTheory Complex Filter WithLp
open scoped InnerProductSpace Real ComplexConjugate
noncomputable section

abbrev Points (X : Type*) := WithLp 2 (X × X)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def point (q p : X) : Points X := toLp 2 (q,p)

def canonical (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Frame (Points X) where
  J := {
    toFun z := point z.snd (-z.fst)
    invFun z := point (-z.snd) z.fst
    map_add' z w := by
      apply ofLp_injective 2
      simp [point,add_comm]
    map_smul' c z := by
      apply ofLp_injective 2
      simp [point]
    left_inv z := by
      apply ofLp_injective 2
      simp [point]
      rfl
    right_inv z := by
      apply ofLp_injective 2
      simp [point]
      rfl
    norm_map' z := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2]
      simp [point, add_comm] }
  skew z w := by
    change ⟪z.snd,w.fst⟫_ℝ + ⟪-z.fst,w.snd⟫_ℝ =
      -(⟪w.snd,z.fst⟫_ℝ + ⟪-w.fst,z.snd⟫_ℝ)
    rw [inner_neg_left,inner_neg_left]
    rw [real_inner_comm w.snd,real_inner_comm w.fst]
    ring

theorem form (z w : Points X) :
    ⟪(canonical X).J z,w⟫_ℝ = ⟪z.snd,w.fst⟫_ℝ - ⟪z.fst,w.snd⟫_ℝ := by
  change ⟪z.snd,w.fst⟫_ℝ + ⟪-z.fst,w.snd⟫_ℝ = _
  rw [inner_neg_left,sub_eq_add_neg]

def factor (z : Points X) (x : X) :=
  exp (↑(2 * π * ⟪z.snd, x - (1/2 : ℝ) • z.fst⟫_ℝ) * I)

@[simp] theorem factor_norm (z : Points X) (x : X) : ‖factor z x‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem factor_mul (z w : Points X) (x : X) :
    factor z x * factor w (x-z.fst) = phase (canonical X) z w * factor (z+w) x := by
  simp only [factor,phase,form,add_fst,add_snd,← exp_add]
  congr 1
  simp only [inner_sub_right,real_inner_smul_right,inner_add_left,inner_add_right,
    real_inner_comm z.fst w.snd]
  push_cast
  ring

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

abbrev Space (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :=
  Lp ℂ 2 (volume : Measure X)

theorem shifted {p : X → Prop} (q : X) (h : ∀ᵐ x, p x) : ∀ᵐ x, p (x-q) :=
  (measurePreserving_sub_right volume q).quasiMeasurePreserving.ae h

def translate (q : X) (u : Space X) : Space X :=
  Lp.compMeasurePreserving (fun x => x-q) (measurePreserving_sub_right volume q) u

theorem translate_ae (q : X) (u : Space X) : ⇑(translate q u) =ᵐ[volume] fun x => u (x-q) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem mem (z : Points X) (u : Space X) :
    MemLp (fun x => factor z x * u (x-z.fst)) 2 volume := by
  have hm : Measurable (fun x => factor z x * u (x-z.fst)) := by
    have hu := (Lp.stronglyMeasurable u).measurable
    unfold factor
    fun_prop
  apply (Lp.memLp (translate z.fst u)).of_le hm.aestronglyMeasurable
  filter_upwards [translate_ae z.fst u] with x e
  simp [e]

def act (z : Points X) (u : Space X) : Space X := (mem z u).toLp _

theorem formula (z : Points X) (u : Space X) :
    ⇑(act z u) =ᵐ[volume] fun x => factor z x * u (x-z.fst) := (mem z u).coeFn_toLp

theorem norm (z : Points X) (u : Space X) : ‖act z u‖ = ‖u‖ := by
  have eq : ∀ᵐ x, ‖act z u x‖ = ‖translate z.fst u x‖ := by
    filter_upwards [formula z u,translate_ae z.fst u] with x a b
    simp [a,b]
  exact (le_antisymm (Lp.norm_le_norm_of_ae_le (eq.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (eq.mono fun _ e => e.ge))).trans
      (Lp.norm_compMeasurePreserving _ (measurePreserving_sub_right volume z.fst))

theorem zero (u : Space X) : act 0 u = u := by
  apply Lp.ext
  filter_upwards [formula 0 u] with x h
  simp [h,factor]

theorem compose (z w : Points X) (u : Space X) :
    act z (act w u) = phase (canonical X) z w • act (z+w) u := by
  apply Lp.ext
  filter_upwards [formula z (act w u),shifted z.fst (formula w u),
    Lp.coeFn_smul (phase (canonical X) z w) (act (z+w) u),
    formula (z+w) u] with x a b c d
  simp only [a,b,c,d,Pi.smul_apply,smul_eq_mul,add_fst,← sub_add_eq_sub_sub,
    ← mul_assoc,factor_mul]

def unitary (z : Points X) : Space X ≃ₗᵢ[ℂ] Space X where
  toFun := act z
  map_add' u v := by
    apply Lp.ext
    filter_upwards [formula z (u+v),shifted z.fst (Lp.coeFn_add u v),
      Lp.coeFn_add (act z u) (act z v),formula z u,formula z v] with x a b c d e
    simp only [a,b,c,d,e,Pi.add_apply,mul_add]
  map_smul' c u := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [formula z (c • u),shifted z.fst (Lp.coeFn_smul c u),
      Lp.coeFn_smul c (act z u),formula z u] with x a b d e
    simp only [a,b,d,e,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  invFun := act (-z)
  left_inv u := by rw [compose,phase_inv,neg_add_cancel,zero,one_smul]
  right_inv u := by
    rw [compose,add_neg_cancel,zero,show phase (canonical X) z (-z) = 1 by
      simpa using phase_inv (canonical X) (-z),one_smul]
  norm_map' := norm z

def system (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :
    System (canonical X) (Space X) where
  W := unitary
  zero := zero
  mul := compose

theorem system_formula (z : Points X) (u : Space X) :
    ⇑((system X).W z u) =ᵐ[volume] fun x => factor z x * u (x-z.fst) := formula z u

end
end Theory.Weyl.Model
