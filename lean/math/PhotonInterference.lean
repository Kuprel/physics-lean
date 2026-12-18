import math.PhotonReality
import math.InterferenceReadout

/-!
# Recovering field covariance by vacuum interference

In the reference frame the vector is a superposition of the vacuum and
a single mode. Transport the vector by the mode map and its covector by
the inverse map. This does not presuppose that the mode map is unitary.
Repeating the same comparison with the mode multiplied by i separates
the two off-diagonal matrix elements.
-/
namespace Theory.MaxwellReadings
noncomputable section
open FieldPolynomials PhotonField SpinPoincare SymmetricAlgebra
open scoped InnerProductSpace ComplexConjugate

def probe (x : One) : Module.Dual ℂ One :=
  ∑ b : Bool, (innerₛₗ ℂ (x b)).comp (LinearMap.proj b)

theorem probe_apply (x y : One) :
    probe x y = ⟪(WithLp.toLp 2 x : Modes),WithLp.toLp 2 y⟫_ℂ := by
  rw [probe,LinearMap.sum_apply,PiLp.inner_apply]
  rfl

theorem probe_separates {v w : One} (h : ∀ x, probe x v = probe x w) : v = w := by
  have zero : probe (v-w) (v-w) = 0 := by rw [map_sub,h,sub_self]
  rw [probe_apply,inner_self_eq_zero] at zero
  exact sub_eq_zero.mp (congrArg WithLp.ofLp zero)

theorem probe_phase (x y : One) :
    probe (Complex.I • x) y = -Complex.I * probe x y := by
  simp only [probe,LinearMap.sum_apply,LinearMap.comp_apply,innerₛₗ_apply_apply,
    Pi.smul_apply,inner_smul_left,Complex.conj_I,Finset.mul_sum]

/-- Comparing one complex amplitude for every superposition determines
the linear and conjugate-linear terms separately. -/
theorem interference_iff (a b : Module.Dual ℂ One) (v w : One) :
    (∀ x, a x + probe x v = b x + probe x w) ↔ a = b ∧ v = w := by
  constructor
  · intro h
    have linear (x : One) : a x = b x := by
      have h' := h (Complex.I • x)
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,probe_phase,probe_phase] at h'
      apply sub_eq_zero.mp
      have hz : Complex.I * (a x - b x) = 0 := by
        linear_combination Complex.I / 2 * h x + 1 / 2 * h'
      exact (mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
    refine ⟨LinearMap.ext linear,probe_separates fun x => ?_⟩
    exact add_left_cancel ((h x).trans (by rw [linear]))
  · rintro ⟨rfl,rfl⟩ _
    rfl

/-- Read the constant and linear coefficients of the field applied
to a vacuum plus a single generator. -/
theorem superposition (u η : Module.Dual ℂ One) (v x : One) :
    let p := field u v (1 + ι ℂ One x)
    vacuum p + vacuum (lower η p) = u x + η v := by
  simp [apply_field,vacuum,Derivation.leibniz,algebraMapInv_ι]

def signal (D : Detector) (g : Lifted) (f : Test) (x : One) : ℂ :=
  let p := strengthField D (D.change g f) (1 + ι ℂ One (D.carry g x))
  let η := (probe x).comp (D.carry g).symm.toLinearMap
  vacuum p + vacuum (lower η p)

theorem signal_value (D : Detector) (g : Lifted) (f : Test) (x : One) :
    signal D g f x =
      D.absorb (D.change g f) (D.carry g x) + probe x ((D.carry g).symm (D.emit (D.change g f))) :=
  superposition _ _ _ _

theorem signal_iff (D : Detector) (g : Lifted) (f : Test) :
    (∀ x, signal D g f x = signal D 1 f x) ↔
    D.emit (D.change g f) = D.carry g (D.emit f) ∧
      ∀ v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v := by
  have one (x : One) : signal D 1 f x = D.absorb f x + probe x (D.emit f) := by
    rw [signal_value,map_one,map_one]
    rfl
  simp only [one,signal_value D g]
  refine (interference_iff ((D.absorb (D.change g f)).comp (D.carry g).toLinearMap)
    (D.absorb f) ((D.carry g).symm (D.emit (D.change g f))) (D.emit f)).trans ?_
  rw [LinearEquiv.symm_apply_eq,LinearMap.ext_iff,and_comm]
  rfl

/-- One and the same reference offset is used before and after transport. -/
def frameReadout (D : Detector) (g : Lifted) (q : Test × One × Fin 3) : Bool → ℝ :=
  InterferenceReadout.read (signal D g q.1 q.2.1) q.2.2

theorem frameReadout_range (D : Detector) (g : Lifted) (q : Test × One × Fin 3) (b : Bool) :
    frameReadout D g q b ∈ Set.Icc (0:ℝ) 1 :=
  InterferenceReadout.range _ _ _

theorem frameReadout_total (D : Detector) (g : Lifted) (q : Test × One × Fin 3) :
    ∑ b, frameReadout D g q b = 1 :=
  InterferenceReadout.total _ _

theorem recover_signal (D : Detector) (g : Lifted) (f : Test) (x : One) :
    InterferenceReadout.decode (fun r => frameReadout D g (f,x,r) false) = signal D g f x :=
  InterferenceReadout.recover (signal D g f x)

theorem frameReadout_iff (D : Detector) :
    (∀ g k q b, frameReadout D g q b = frameReadout D k q b) ↔
    ∀ g f p, transform D g (strengthField D f p) =
      strengthField D (D.change g f) (transform D g p) := by
  have test (g f) := (signal_iff D g f).trans covariance_iff.symm
  constructor
  · intro h g f
    apply (test g f).mp
    intro x
    exact (recover_signal D g f x).symm.trans ((congrArg InterferenceReadout.decode
      (funext fun r => h g 1 (f,x,r) false)).trans (recover_signal D 1 f x))
  · intro h g k q b
    simp only [frameReadout,(test g q.1).mpr (h g q.1),(test k q.1).mpr (h k q.1)]

variable {D : Detector}

/-- Frame-independent probabilities determine both one-particle laws.
The proof of covariance on the polynomial space is reversible. -/
theorem recover_modes
    (same : ∀ g k q b, frameReadout D g q b = frameReadout D k q b)
    (g : Lifted) (f : Test) :
    D.emit (D.change g f) = D.carry g (D.emit f) ∧
      ∀ v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v :=
  covariance_iff.mp ((frameReadout_iff D).mp same g f)

theorem invariant_of_readout
    (same : ∀ g k q b, frameReadout D g q b = frameReadout D k q b)
    (g : Lifted) (l : List Test) : correlation D (l.map (D.change g)) = correlation D l :=
  invariant (fun k => (recover_modes same g k).1) (fun f => (recover_modes same g f).2) l

end
end Theory.MaxwellReadings
