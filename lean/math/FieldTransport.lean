import math.FieldPolynomials

/-!
# Transporting creation and annihilation on the symmetric algebra

To compare two polynomial fields along a linear map, it suffices to
compare the vector created from the vacuum and the functional recovered
on degree one. The converse holds even for a noninvertible linear map.
-/
namespace Theory.FieldPolynomials
noncomputable section
open SymmetricAlgebra
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Linear tests distinguish the degree-one generators in any dimension. -/
theorem generator_injective : Function.Injective (ι ℂ V) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  rw [map_sub,sub_eq_zero]
  simpa only [lift_ι_apply] using congrArg (SymmetricAlgebra.lift φ) h

/-- Substitution of a linear image for each generator. -/
def liftMap (T : V →ₗ[ℂ] W) : Poly V →ₐ[ℂ] Poly W :=
  SymmetricAlgebra.lift ((ι ℂ W).comp T)

theorem lift_generator (T : V →ₗ[ℂ] W) (x : V) :
    liftMap T (ι ℂ V x) = ι ℂ W (T x) := by
  rw [liftMap,lift_ι_apply]
  rfl

variable {T : V →ₗ[ℂ] W} {a : Module.Dual ℂ V} {b : Module.Dual ℂ W}
  {v : V} {w : W}

/-- Compatibility of the two covectors on generators extends by the product rule. -/
theorem lower_covariant (incoming : ∀ x, b (T x) = a x) (p : Poly V) :
    liftMap T (lower a p) = lower b (liftMap T p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap c => simp
  | ι x => rw [lower_generator,lift_generator,lower_generator,incoming,AlgHom.commutes]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul p q hp hq => simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hp,hq]

theorem transport_iff :
    (∀ p, liftMap T (field a v p) = field b w (liftMap T p)) ↔
      T v = w ∧ ∀ x, b (T x) = a x := by
  constructor
  · intro h
    have hv : T v = w := by
      apply generator_injective
      simpa only [apply_field,map_one,Derivation.map_one_eq_zero,zero_add,mul_one,lift_generator]
        using h 1
    refine ⟨hv,fun x => ?_⟩
    have he := h (ι ℂ V x)
    rw [apply_field,apply_field,map_add,map_mul,lift_generator,lift_generator,
      lower_generator,lower_generator,AlgHom.commutes,hv] at he
    exact ((algebraMap_leftInverse W).injective (add_right_cancel he)).symm
  · rintro ⟨outgoing,incoming⟩ p
    rw [apply_field,apply_field,map_add,map_mul,lift_generator,lower_covariant incoming,outgoing]

/-- A single scalar symmetry is equivalent to commutation on every degree. -/
theorem commute_iff_pairing (u w : Module.Dual ℂ V) (v y : V) :
    Commute (field u v) (field w y) ↔ u y = w v := by
  constructor
  · intro h
    have e : field u v (field w y 1) = field w y (field u v 1) :=
      DFunLike.congr_fun h.eq 1
    exact (two_point u w v y).symm.trans ((congrArg vacuum e).trans (two_point w u y v))
  · intro e
    show field u v * field w y = field w y * field u v
    ext p
    apply sub_eq_zero.mp
    exact (commutator u w v y p).trans (by rw [e,sub_self,zero_smul])

end
end Theory.FieldPolynomials
