import FromAxioms.HelicityParity

/-!
# The parity extension of the massless pair

Use the Hilbert direct sum of the two signed representations, with
false indexing n/2 and true indexing -n/2. Parity exchanges the two
components by mutually inverse unitaries.
-/

namespace FromAxioms.HelicityReflection
noncomputable section
open SpinFrame SpinPoincare SpinOrbit Wigner Matrix SpinWave MeasureTheory
open scoped ComplexConjugate
open ParticleHilbert Filter
open scoped ENNReal

abbrev Pair := PiLp 2 (fun _ : Bool => LightSpace)
abbrev Operator := Pair ≃ₗᵢ[ℂ] Pair

def both (n : ℤ) : Lifted →* Operator where
  toFun g := LinearIsometryEquiv.piLpCongrRight 2 fun b =>
    light (if b then -n else n) g
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply WithLp.ofLp_injective 2
    funext b
    change light (if b then -n else n) 1 (x b) = x b
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    apply WithLp.ofLp_injective 2
    funext b
    change light (if b then -n else n) (g*h) (x b) = _
    rw [map_mul]
    rfl

theorem both_apply (n : ℤ) (g : Lifted) (x : Pair) (b : Bool) :
    (both n g x) b = light (if b then -n else n) g (x b) := rfl

theorem strong (n : ℤ) (x : Pair) : Continuous (fun g => both n g x) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Bool => LightSpace)).comp
  apply continuous_pi
  intro b
  exact light_strong (if b then -n else n) (x b)

def P (n : ℤ) : Operator :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ LightSpace Equiv.boolNot).trans
    (LinearIsometryEquiv.piLpCongrRight 2 (fun b : Bool =>
      if b then transfer n else (transfer n).symm))

theorem p_left (n : ℤ) (x : Pair) :
    (P n x) false = (transfer n).symm (x true) := rfl
theorem p_right (n : ℤ) (x : Pair) :
    (P n x) true = transfer n (x false) := rfl

theorem square (n : ℤ) : P n * P n = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  change P n (P n x) = x
  apply WithLp.ofLp_injective 2
  funext b
  cases b
  · rw [p_left,p_right,LinearIsometryEquiv.symm_apply_apply]
  · rw [p_right,p_left,LinearIsometryEquiv.apply_symm_apply]

theorem parity_covariance (n : ℤ) (g : Lifted) :
    P n * both n g = both n (parity g) * P n := by
  apply LinearIsometryEquiv.ext
  intro x
  change P n (both n g x) = both n (parity g) (P n x)
  apply WithLp.ofLp_injective 2
  funext b
  cases b
  · rw [p_left,both_apply,both_apply,p_left]
    apply (transfer n).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change light (-n) g (x true) =
      transfer n (light n (parity g) ((transfer n).symm (x true)))
    rw [parity_action,parity_twice,LinearIsometryEquiv.apply_symm_apply]
  · rw [p_right,both_apply,both_apply,p_right]
    exact parity_action _ _ _


abbrev C₂ := Multiplicative (ZMod 2)
def odd : C₂ := Multiplicative.ofAdd 1

theorem dichotomy (b : C₂) : b = 1 ∨ b = odd := by
  exact (show ∀ a : C₂, a = 1 ∨ a = odd by decide) b

def signAction {G : Type*} [Group G] (a : G) (ha : a*a = 1) : C₂ →* G where
  toFun b := if b = 1 then 1 else a
  map_one' := if_pos rfl
  map_mul' b c := by
    have h : odd ≠ 1 := by decide
    have ht : odd * odd = 1 := by decide
    rcases dichotomy b with rfl|rfl <;> rcases dichotomy c with rfl|rfl <;>
      simp [ht,h,ha]

def inversion : MulAut Lifted := MulEquiv.ofBijective parity
  (Function.Involutive.bijective parity_twice)

def parityGroup : C₂ →* MulAut Lifted :=
  signAction inversion (MulEquiv.ext parity_twice)

def involution (n : ℤ) := signAction (P n) (square n)

theorem compatibility (n : ℤ) (b : C₂) :
    (both n).comp (parityGroup b).toMonoidHom =
      (MulAut.conj (involution n b)).toMonoidHom.comp (both n) := by
  apply MonoidHom.ext
  intro g
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
  rcases dichotomy b with rfl|rfl
  · rw [map_one,map_one,inv_one,one_mul,mul_one]
    rfl
  · change both n (parity g) = P n * both n g * (P n)⁻¹
    rw [parity_covariance,mul_inv_cancel_right]

abbrev Extended := Lifted ⋊[parityGroup] C₂

/-- A genuine unitary representation of the parity extension. -/
def extended (n : ℤ) : Extended →* Operator :=
  SemidirectProduct.lift (both n) (involution n) (compatibility n)

theorem connected (n : ℤ) (g : Lifted) :
    extended n (SemidirectProduct.inl g) = both n g :=
  SemidirectProduct.lift_inl _ _ _ _

theorem inversion_operator (n : ℤ) :
    extended n (SemidirectProduct.inr odd) = P n := by
  rw [extended,SemidirectProduct.lift_inr]
  rfl

/-- Strong continuity on both components of the group. -/
theorem extended_strong (n : ℤ) (x : Pair) (b : C₂) :
    Continuous (fun g => extended n (SemidirectProduct.mk g b) x) :=
  strong n (involution n b x)


end
end FromAxioms.HelicityReflection
