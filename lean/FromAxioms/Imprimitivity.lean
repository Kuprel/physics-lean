import FromAxioms.MomentumProjection
import FromAxioms.NullOrbit

/-!
# The system of imprimitivity of a particle

For any closed subspace, stability under translations is equivalent to
stability under the momentum projections. Adding the spinor action gives
an irreducible covariant system carried by a single transitive orbit.
-/

namespace FromAxioms.Imprimitivity
open MeasureTheory Filter TranslationSpectrum SpectralCharacters MomentumProjection
open Matrix Wigner SpinFrame SpinPoincare MomentumSpectrum SharpMass
open scoped ENNReal
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  (D : Data X H)

theorem realization (x : H) :
    ∃ F : Lp ℂ 2 (D.μ x) →ₗᵢ[ℂ] H, (∀ L, F (vec (D.μ x) L) = D.T L x) ∧
      ∀ s (hs : MeasurableSet s), P D hs x = F (cut (D.μ x) hs) := by
  obtain ⟨F,hF,_,d⟩ := D.cyclic x
  refine ⟨F,hF,fun s hs => ?_⟩
  apply MomentumProjection.unique D hs
  · apply (D.null_iff _ _).mpr
    rw [d,cut_distribution,Measure.restrict_apply hs.compl,Set.compl_inter_self,measure_empty]
  · have eq : x - F (cut (D.μ x) hs) = F (cut (D.μ x) hs.compl) := by
      rw [sub_eq_iff_eq_add, add_comm,← map_add,MomentumProjection.split,hF,D.zero]
    apply (D.null_iff _ _).mpr
    rw [eq,d,cut_distribution,Measure.restrict_apply hs,Set.inter_compl_self,measure_empty]

theorem stable (S : Submodule ℂ H) (closed : IsClosed (S : Set H)) (x : H) :
    (∀ L, D.T L x ∈ S) ↔ ∀ s (hs : MeasurableSet s), P D hs x ∈ S := by
  obtain ⟨F,a,b⟩ := realization D x
  constructor
  · intro h s hs
    have full := CyclicIsometry.full (S := S.comap F.toLinearMap) SpectralCharacters.total
      (closed.preimage F.continuous) (fun L => show F (vec (D.μ x) L) ∈ S from a L ▸ h L)
    rw [b]
    exact show cut (D.μ x) hs ∈ S.comap F.toLinearMap from full.symm ▸ Submodule.mem_top
  · intro h L
    rw [← a]
    apply Lp.induction (by norm_num) (fun f => F f ∈ S)
    · intro z s hs fin
      have e : indicatorConstLp 2 hs fin.ne z = z • cut (D.μ x) hs := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := fin.ne) (c := z),
          Lp.coeFn_smul z (cut (D.μ x) hs),cut_ae (μ := D.μ x) hs] with p c u v
        rw [c,u,Pi.smul_apply,v]
        by_cases m : p ∈ s <;> simp [m]
      rw [Lp.simpleFunc.coe_indicatorConst,e,map_smul,← b]
      exact S.smul_mem _ (h _ _)
    · intro f g hf hg _ u v
      rw [map_add]
      exact S.add_mem u v
    · exact closed.preimage F.continuous

end

variable {U : SharpMass.Action H} (h : Eligible U)

def frame (A : Spinor) : Lifted := ⟨0,A⟩

theorem factor (g : Lifted) :
    MomentumSpectrum.translate g.shift * frame g.linear = g := by
  refine Motion.ext ?_ (one_mul _)
  change g.shift + spinFrames 1 *ᵥ (0 : Four) = g.shift
  rw [Matrix.mulVec_zero,add_zero]

theorem covariant (g : Lifted) (s : Set Four) (hs : MeasurableSet s) (x : H) :
    P (data h) hs (U g x) =
      U g (P (data h) ((move g.linear).continuous.measurable hs) x) :=
  MomentumProjection.transport _ _ _ (SharpMass.covariance h g) hs x

theorem irreducible (S : Submodule ℂ H) (closed : IsClosed (S : Set H))
    (spin : ∀ A x, x ∈ S → U (frame A) x ∈ S)
    (spectral : ∀ s (hs : MeasurableSet s) x, x ∈ S → P (data h) hs x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  apply h.irreducible S closed
  intro g x hx
  let y := U (frame g.linear) x
  have hy := (stable (data h) S closed y).mpr
    (fun s hs => spectral _ hs _ (spin _ x hx)) (paired g.shift)
  change U (MomentumSpectrum.translate (displacement (paired g.shift))) (U (frame g.linear) x) ∈ S at hy
  rw [unpair] at hy
  rw [← factor g,map_mul]
  exact hy

end
end FromAxioms.Imprimitivity
