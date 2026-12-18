import math.WeylPropagator
import math.DysonEvolution

/-!
# Quantizing a linear Hamiltonian equation

The time-ordered evolution preserves the alternating form by the
product rule. This gives canonical transport, then a quantum evolution
without an assumed unitary implementation of the classical dynamics.
-/

namespace Theory.Weyl
noncomputable section
open scoped InnerProductSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {F : Frame V} {L : ℝ → V →L[ℝ] V}

def Infinitesimal (F : Frame V) (L : V →L[ℝ] V) :=
  ∀ z w, ⟪F.J (L z),w⟫_ℝ + ⟪F.J z,L w⟫_ℝ = 0

def flow (h : Continuous L) : Motion V := fun s t =>
  LinearEquiv.ofLinearMap (Dyson.U L s t).toLinearMap (Dyson.U L t s).toLinearMap
    (by
      ext x
      exact DFunLike.congr_fun ((Dyson.transfer h t s t).trans (Dyson.initial t h)) x)
    (by
      ext x
      exact DFunLike.congr_fun ((Dyson.transfer h s t s).trans (Dyson.initial s h)) x)

theorem flow_rate (h : Continuous L) (s t : ℝ) (z : V) :
    HasDerivAt (fun u => flow h s u z) (L t (flow h s t z)) t :=
  Dyson.trajectory h s z t

theorem flow_start (h : Continuous L) (s : ℝ) (z : V) : flow h s s z = z :=
  DFunLike.congr_fun (Dyson.initial s h) z

theorem canonical_flow (h : Continuous L) (hl : ∀ t, Infinitesimal F (L t)) :
    Canonical F (flow h) where
  symplectic s t z w := by
    let f := fun r => ⟪F.J (flow h s r z),flow h s r w⟫_ℝ
    have d (r : ℝ) : HasDerivAt f 0 r := by
      have dz := (F.J.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
        (x := flow h s r z)).comp_hasDerivAt r (flow_rate h s r z)
      exact (dz.inner ℝ (flow_rate h s r w)).congr_deriv
        ((add_comm _ _).trans (hl r (flow h s r z) (flow h s r w)))
    change f t = _
    rw [is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
      (fun r => (d r).deriv) t s]
    simp [f,flow_start]
  compose s t r z := DFunLike.congr_fun (Dyson.transfer h s t r) z
  continuous s z := continuous_iff_continuousAt.mpr fun t => (flow_rate h s t z).continuousAt

theorem quantize_flow [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (S : System F H)
    (hr : S.Regular) (hi : S.Irreducible) (h : Continuous L)
    (hl : ∀ t, Infinitesimal F (L t)) :
    ∃ U, Quantizes S (flow h) U :=
  (canonical_flow h hl).quantize S hr hi

end
end Theory.Weyl
