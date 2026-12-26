import math.MassiveScalar
import math.SpinorOverlap
import math.ChargedExterior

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

abbrev State (m : ℝ) := Fock (H m × H m)

def field (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (r : ℝ) (i : Index) : Module.End ℂ (State m) :=
  psi (κ • bra (packet hm he r false i)) (lam • packet hm he r true i)

def fieldStar (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (r : ℝ) (i : Index) :
    Module.End ℂ (State m) :=
  adjoint (conj lam • bra (packet hm he r true i)) (conj κ • packet hm he r false i)

/-- The magnitude q is a parameter. The opposite signs follow from the
phase action on the full finite-particle algebra. -/
theorem charges (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (r q t : ℝ) (i : Index) (w : State m) :
    let phase (a : ℝ) := Complex.exp (Complex.I * (a:ℂ) * t)
    let G := ExteriorAlgebra.map (sectors (V := H m) (phase q))
    G (field hm he κ lam r i w) = phase (-q) • field hm he κ lam r i (G w) ∧
    G (fieldStar hm he κ lam r i w) = phase q • fieldStar hm he κ lam r i (G w) := by
  have h := ChargedExterior.charges (κ • bra (packet hm he r false i))
    (conj lam • bra (packet hm he r true i)) (conj κ • packet hm he r false i)
    (lam • packet hm he r true i) (Complex.exp_ne_zero (Complex.I * (q:ℂ) * t)) w
  simpa only [field,fieldStar,Complex.ofReal_neg,mul_neg,neg_mul,Complex.exp_neg] using h

theorem orderings (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (r : ℝ) (i : Fin 2) :
    vacuum (field hm he κ lam 0 (.inl i) (fieldStar hm he κ lam r (.inr i) 1)) =
      ((‖κ‖^2 : ℝ) : ℂ) * ((m:ℂ) * LocalSpin.W (spectrum m) ε (-r)) ∧
    vacuum (fieldStar hm he κ lam r (.inr i) (field hm he κ lam 0 (.inl i) 1)) =
      ((‖lam‖^2 : ℝ) : ℂ) * (-(m:ℂ) * LocalSpin.W (spectrum m) ε r) := by
  have h₁ := overlap hm he 0 r false i
  have h₂ := overlap hm he r 0 true i
  simp only [first,second,Bool.false_eq_true,ite_false,ite_true,zero_sub,sub_zero] at h₁ h₂
  unfold field fieldStar psi adjoint
  rw [two_point,two_point]
  change κ * bra _ (conj κ • packet hm he r false (.inr i)) = _ ∧
    conj lam * bra _ (lam • packet hm he 0 true (.inl i)) = _
  rw [map_smul, map_smul, h₁, h₂, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.mul_conj,
    ← mul_assoc (conj lam) lam, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  exact ⟨rfl,rfl⟩

abbrev Event := SpinFrame.Four

end
end Theory.MassiveSpinorField
