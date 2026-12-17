import FromAxioms.ModularPackets
import FromAxioms.StripTwice

/-!
# Holomorphic relative powers on bounded packets

The continuous logarithm can be arbitrary off the support. The
resolvent equation on the support gives each successive graph
condition, including the two backward steps.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

namespace Packet

variable (p : Packet M a b x)

def oper (z : ℂ) := SpectralPhases.run (Φ M a b) p.q z
def atTime (z : ℂ) := p.oper z x

theorem zero : p.atTime 0 = x := by
  rw [atTime,oper,SpectralPhases.run_zero,one_apply_eq_self]

theorem diff : Differentiable ℂ p.oper :=
  SpectralPhases.run_diff _ _ (cont_Φ M a b)

theorem bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re| ≤ 1 → ‖p.oper z‖ ≤ A :=
  SpectralPhases.run_bound _ _ (cont_Φ M a b)

theorem adjoint (z : ℂ) : star (p.oper z) = p.oper (conj z) :=
  SpectralPhases.run_star _ _ _

theorem at_eq (z : ℂ) :
    p.atTime z = Φ M a b (SpectralPhases.continuation p.q z * p.f) p.seed := by
  rw [map_mul,mul_apply_eq_comp,p.eq]
  rfl

theorem shift (z : ℂ) (t : ℝ) :
    p.atTime (z + axis t) = (flow M a b).U t (p.atTime z) := by
  rw [p.at_eq,p.at_eq]
  symm
  apply SpectralPhases.localized
  intro w
  simp only [ContinuousMap.mul_apply,SpectralPhases.continuation_apply]
  by_cases h : p.f w = 0
  · simp [h]
  have e : (frequency M.toStarSubalgebra a b).f w = p.q w := (p.support w h).2.2.symm
  rw [e,add_mul,Complex.exp_add,SpectralPhases.wave,Complex.ofReal_mul,axis,
    show t * Complex.I * ↑(p.q w) = ↑(p.q w) * t * Complex.I by ring]
  ring

theorem time (t : ℝ) : p.atTime (axis t) = (flow M a b).U t x := by
  simpa only [p.zero,zero_add] using p.shift 0 t

theorem next (z : ℂ) : C M a b (p.atTime z + p.atTime (z+1)) = p.atTime z := by
  let j := SpectralPhases.continuation p.q
  let c := coord M.toStarSubalgebra a b
  have h : c * (j z * p.f + j (z+1) * p.f) = j z * p.f := by
    ext w : 1
    simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,j,
      SpectralPhases.continuation_apply,c,real_coord]
    by_cases e : p.f w = 0
    · simp [e]
    obtain ⟨hp,hl,hq⟩ := p.support w e
    have eq : Complex.exp ↑(p.q w) = ↑((1-value w)/value w) := by
      rw [← Complex.ofReal_exp,hq,logValue,Real.exp_log (div_pos (sub_pos.mpr hl) hp)]
    rw [add_mul,one_mul,Complex.exp_add,eq,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_one]
    have hw : (value w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
    ring
  have r : Φ M a b c = C M a b := cfcHom_id _
  rw [p.at_eq,p.at_eq,← r,← add_apply,← map_add,← mul_apply_eq_comp,← map_mul,h]

theorem step (z : ℂ) :
    Step M a b (p.atTime z) (p.atTime (1+z)) (p.atTime (-1+z)) := by
  refine ⟨by rw [add_comm (1:ℂ),p.next],?_,p.atTime (-1+(-1+z)),?_⟩
  · simpa only [show (-1:ℂ)+z+1=z by ring] using p.next (-1+z)
  simpa only [show (-1:ℂ)+(-1+z)+1=-1+z by ring] using p.next (-1+(-1+z))

def compress : Packet M a b (C M a b x) where
  seed := p.seed
  f := coord M.toStarSubalgebra a b * p.f
  q := p.q
  eq := by
    rw [map_mul,mul_apply_eq_comp,p.eq]
    unfold Φ calcOp coord C
    rw [cfcHom_id]
  support w h := p.support w (fun e => h (by rw [ContinuousMap.mul_apply,e,mul_zero]))

theorem form (p : Packet M a b u) (r : Packet M a c v)
    (X : H →L[ℂ] H) (z : ℂ) :
    ⟪v,r.oper z (X (p.oper (-z) u))⟫_ℂ = ⟪r.atTime (conj z),X (p.atTime (-z))⟫_ℂ := by
  rw [atTime,← r.adjoint,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem band (p : Packet M a b u) (r : Packet M a c v) (X : H →L[ℂ] H) :
    Band (fun z => ⟪v,r.oper z (X (p.oper (-z) u))⟫_ℂ) 1 := by
  obtain ⟨A,hA,a⟩ := r.bound
  obtain ⟨B,hB,b⟩ := p.bound
  refine ⟨?_,‖v‖ * (A * (‖X‖ * (B * ‖u‖))),fun z hz => ?_⟩
  · exact (innerSL ℂ v).differentiable.comp
      (r.diff.clm_apply (X.differentiable.comp
        ((p.diff.comp differentiable_id.neg).clm_apply (differentiable_const _))))
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ((r.oper z).le_opNorm _).trans
  refine mul_le_mul (a z hz) ?_ (norm_nonneg _) hA
  apply (X.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((p.oper (-z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (b _ (by simpa using hz)) (norm_nonneg _))

end Packet

end
end FromAxioms.RelativeGraph.Resolvent
