import FromAxioms.AdSCutoff
import FromAxioms.AdSSymmetry

/-!
# Renormalized Brown–York stress of the reconstructed AdS₃ metric

Use the dimensionless boundary coordinates of `AdSGravity`. The stress
per unit angle is L/(4πG) times the geometric tensor of `AdSStress`.
Integrating each chiral half over 2π gives the BTZ energy convention.
-/

namespace FromAxioms.BrownYork
noncomputable section
open AdSBoundary AdSCutoff CutoffForm Filter Topology
open scoped Real

variable {L : ℝ} (s : Solutions L) (G t x : ℝ)

def cutoff (q : ℝ) :=
  YorkMomentum.stress G L (firstForm s t x q) (secondForm s t x q)

def read (T : AdSStress.Tensor) (t x : ℝ) : Mat :=
  Matrix.of fun i j => (T i j : AdSStress.Plane → ℝ) ![t,x]

theorem geometric :
    mat (BondiLimit.physical (P s t x) (Q s t x) L G) =
      (L/(4*π*G)) • read (AdSStress.stress s.val) t x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem form_limit (hl : 0 < L) :
    Tendsto (cutoff s G t x) atTop
      (𝓝 (BondiLimit.physical (P s t x) (Q s t x) L G)) := by
  have h := (BondiLimit.brown_york (P s t x) (Q s t x) (U s t x) (V s t x) L G hl).comp approach
  exact h.congr' (Eventually.of_forall fun q => by
    rw [cutoff,first_eq _ _ _ _ hl.ne',second_eq _ _ _ _ hl.ne'];rfl)

/-- The complete covariant tensor, including both off-diagonal entries. -/
theorem limit (hl : 0 < L) :
    Tendsto (fun q => mat (cutoff s G t x q)) atTop
      (𝓝 ((L/(4*π*G)) • read (AdSStress.stress s.val) t x)) := by
  have hc : Continuous mat := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop
  rw [← geometric]
  exact (hc.tendsto _).comp (form_limit s G t x hl)

/-- At any timelike cutoff the very tensor whose limit is computed here
is the one multiplying the metric variation in the regulated action. -/
theorem response (q a b : ℝ) (F : RegulatedAction.Family)
    {H V E : ℝ → Form} (hr : RegulatedAction.Regular a b F)
    (hv : RegulatedAction.Variation a b F H V E)
    (hh : F.h 0 b = firstForm s t x q) (hk : F.K 0 b = secondForm s t x q) :
    HasDerivAt (RegulatedAction.regulated a b G L F)
      (vol (firstForm s t x q) / 2 * pairing (firstForm s t x q) (cutoff s G t x q) (H b)) 0 := by
  rw [cutoff,← hh,← hk]
  exact RegulatedAction.brown_york G L hr hv

theorem read_injective {T S : AdSStress.Tensor} (e : ∀ t x, read T t x = read S t x) :
    T = S := by
  ext i j y
  have he := congrFun (congrFun (e (y 0) (y 1)) i) j
  simp only [read,Matrix.of_apply] at he
  rwa [show ![y 0,y 1] = y by ext r;fin_cases r <;> rfl] at he

/-- The physical limits still reconstruct exactly one solution. -/
theorem unique (hl : 0 < L) (hg : 0 < G) (T : AdSStress.Stresses) :
    ∃! s : Solutions L, ∀ t x,
      Tendsto (fun q => mat (cutoff s G t x q)) atTop
        (𝓝 ((L/(4*π*G)) • read T.val t x)) := by
  let b := AdSStress.stressEquiv hl.ne'
  have he : AdSStress.stress (b.symm T).val = T.val := congrArg Subtype.val (b.apply_symm_apply T)
  refine ⟨b.symm T,fun t x => ?_,?_⟩
  · rw [← he]
    exact limit _ _ _ _ hl
  intro u h
  apply b.injective
  rw [b.apply_symm_apply]
  apply Subtype.ext
  apply read_injective
  intro t x
  have e := tendsto_nhds_unique (limit u G t x hl) (h t x)
  exact smul_right_injective _ (by positivity : L/(4*π*G) ≠ 0) e

/-- Integrate the constant BTZ stress over the angular circle. -/
theorem btz (hl : 0 < L) (hg : 0 < G) (M J : ℝ) :
    let S := BondiLimit.physical (2*G*M) (-2*G*J/L) L G
    (∫ _x : ℝ in 0..2*π, (S 0 + S 1)/2) = (M*L-J)/2 ∧
    (∫ _x : ℝ in 0..2*π, (S 0 - S 1)/2) = (M*L+J)/2 := by
  have h := (AdSSymmetry.btz_scale L G _ hl.ne' hg.ne').mpr rfl M J
  rw [← h.1,← h.2]
  simp [BondiLimit.physical,intervalIntegral.integral_const]
  have hp := Real.pi_pos
  constructor <;> field_simp

end
end FromAxioms.BrownYork
