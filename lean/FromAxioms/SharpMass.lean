import FromAxioms.ParticleSpectrum
import FromAxioms.TranslationSpectrum

/-!
# An arbitrary irreducible positive-energy particle has sharp mass

The spectrum condition uses the closed future cone and allows the origin.
Only the scalar translation probabilities are given. Covariance, exclusion
of the origin and concentration on a single orbit are derived here.
-/

namespace FromAxioms.SharpMass
open MeasureTheory Filter Matrix Wigner SpinFrame SpinPoincare MomentumSpectrum
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Action (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Lifted →* (H ≃ₗᵢ[ℂ] H)

structure Eligible (U : Action H) : Prop where
  strong : ∀ x, Continuous (fun g => U g x)
  irreducible : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
    (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤
  nontrivial : ∃ a x, U (MomentumSpectrum.translate a) x ≠ x
  positive : ∀ x, ∃ ν : Measure Four, IsFiniteMeasure ν ∧
    (∀ᵐ p ∂ν, 0 ≤ p 0 ∧ Wigner.interval p ≤ 0) ∧
    ∀ L, charFunDual ν L = inner ℂ x (U (MomentumSpectrum.translate (displacement L)) x)

def paired (a : Four) : StrongDual ℝ Four :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => p ⬝ᵥ (Gauge.metric *ᵥ a)
      map_add' := fun p q => add_dotProduct p q _
      map_smul' := fun c p => smul_dotProduct c p _ }

theorem unpair (a : Four) : displacement (paired a) = a := by
  have e : (fun i => paired a (Pi.single i 1)) = Gauge.metric *ᵥ a := by
    funext i
    change Pi.single i 1 ⬝ᵥ (Gauge.metric *ᵥ a) = _
    rw [dotProduct_comm,dotProduct_single_one]
  rw [displacement,e,mulVec_mulVec,metric_mul_metric,one_mulVec]

theorem pair (L : StrongDual ℝ Four) (p : Four) :
    p ⬝ᵥ (Gauge.metric *ᵥ displacement L) = L p := by
  have e : ∑ i, p i • (Pi.single i 1 : Four) = p := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have d := congrArg L e
  simp only [map_sum,map_smul,smul_eq_mul] at d
  rw [displacement,Matrix.mulVec_mulVec,metric_mul_metric,one_mulVec,dotProduct,d]

def move (A : Spinor) := LinearMap.toContinuousLinearMap (matrix A).mulVecLin

theorem move_apply (A : Spinor) (p : Four) : move A p = matrix A *ᵥ p := rfl

theorem move_cancel (A : Spinor) (p : Four) : move A (move A⁻¹ p) = p := by
  rw [move_apply,move_apply,mulVec_mulVec,← matrix_mul,mul_inv_cancel,matrix_one,one_mulVec]

theorem transport (A : Spinor) (L : StrongDual ℝ Four) :
    move A (displacement (L.comp (move A))) = displacement L := by
  have eq : paired (move A (displacement (L.comp (move A)))) = L := by
    ext p
    let a := displacement (L.comp (move A))
    change p ⬝ᵥ (Gauge.metric *ᵥ move A a) = L p
    have inv (x : Four) : move A x ⬝ᵥ (Gauge.metric *ᵥ move A a) =
        x ⬝ᵥ (Gauge.metric *ᵥ a) := by
      rw [move_apply,move_apply,← vecMul_transpose,← dotProduct_mulVec,
        mulVec_mulVec,mulVec_mulVec,(SpinFrame.frame A).eq]
    conv_lhs => lhs; rw [← move_cancel A p]
    rw [inv,show a = _ from rfl,pair,ContinuousLinearMap.comp_apply,move_cancel]
  exact (unpair _).symm.trans (congrArg displacement eq)

theorem commute (g : Lifted) (L : StrongDual ℝ Four) :
    g * MomentumSpectrum.translate (displacement (L.comp (move g.linear))) =
    MomentumSpectrum.translate (displacement L) * g := by
  refine Motion.ext ?_ (by exact (mul_one g.linear).trans (one_mul g.linear).symm)
  change g.shift + move g.linear (displacement (L.comp (move g.linear))) =
    displacement L + spinFrames 1 *ᵥ g.shift
  rw [transport,map_one,one_mulVec,add_comm]

variable {U : Action H} (h : Eligible U)

def data : TranslationSpectrum.Data Four H where
  T L := U (MomentumSpectrum.translate (displacement L))
  zero y := by
    have z : MomentumSpectrum.translate (displacement 0) = 1 := by
      refine Motion.ext ?_ rfl
      change displacement 0 = 0
      exact Matrix.mulVec_zero _
    rw [z,map_one]
    rfl
  add L K y := by
    have d : MomentumSpectrum.translate (displacement (L + K)) =
        MomentumSpectrum.translate (displacement L) * MomentumSpectrum.translate (displacement K) := by
      refine Motion.ext ?_ (one_mul _).symm
      change displacement (L + K) = displacement L + spinFrames 1 *ᵥ displacement K
      rw [map_one,one_mulVec]
      exact Matrix.mulVec_add _ _ _
    rw [d,map_mul]
    rfl
  μ x := (h.positive x).choose
  finite x := (h.positive x).choose_spec.1
  spectral x := (h.positive x).choose_spec.2.2

theorem cone (x : H) :
    ∀ᵐ p ∂(data h).μ x, 0 ≤ p 0 ∧ Wigner.interval p ≤ 0 :=
  (h.positive x).choose_spec.2.1

theorem covariance (g : Lifted) (x : H) :
    (data h).μ (U g x) = ((data h).μ x).map (move g.linear) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [(data h).spectral,charFunDual_apply, integral_map (move g.linear).continuous.measurable.aemeasurable
    (show Continuous (fun x => Complex.exp (↑(L x) * Complex.I)) by fun_prop).aestronglyMeasurable]
  change inner ℂ (U g x) (U (MomentumSpectrum.translate (displacement L)) (U g x)) =
    charFunDual ((data h).μ x) (L.comp (move g.linear))
  rw [(data h).spectral,← (U g).inner_map_map x]
  congr 1
  have eq := congrArg (fun k => U k x) (commute g L).symm
  simp only [map_mul] at eq
  exact eq

theorem invariant {s : Set Four} (hs : MeasurableSet s)
    (inv : ∀ A : Spinor, move A ⁻¹' s = s) :
    (data h).nullSpace s = ⊥ ∨ (data h).nullSpace s = ⊤ := by
  apply h.irreducible _ ((data h).closed s)
  intro g x hx
  apply ((data h).null_iff _ _).mpr
  rw [covariance,Measure.map_apply (move g.linear).continuous.measurable hs,inv]
  exact ((data h).null_iff _ _).mp hx

variable [CompleteSpace H]

theorem no_origin (x : H) : ∀ᵐ p ∂(data h).μ x, p ≠ 0 := by
  have i (A : Spinor) : move A ⁻¹' {0} = {0} := by
    ext p
    change move A p = 0 ↔ p = 0
    refine ⟨fun hp => ?_, fun hp => hp.symm ▸ map_zero _⟩
    have e := move_cancel A⁻¹ p
    rw [inv_inv,hp,map_zero] at e
    exact e.symm
  have z := (data h).alternative {0} (measurableSet_singleton 0)
    (invariant h (measurableSet_singleton 0) i)
  rcases z with a | b
  · simpa [ae_iff] using a x
  obtain ⟨v,y,ne⟩ := h.nontrivial
  have fixed : inner ℂ y (U (MomentumSpectrum.translate v) y) = inner ℂ y y := by
    have e : charFunDual ((data h).μ y) (paired v) = charFunDual ((data h).μ y) 0 := by
      rw [charFunDual_apply,charFunDual_apply]
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ p ∂(data h).μ y, p = 0 from ae_iff.mpr (b y)] with p hp
      simp [hp]
    rw [(data h).spectral,(data h).spectral,(data h).zero] at e
    change inner ℂ y (U (MomentumSpectrum.translate (displacement (paired v))) y) = _ at e
    rwa [unpair] at e
  have flip := congrArg (starRingEnd ℂ) fixed
  rw [inner_conj_symm, inner_conj_symm] at flip
  apply False.elim
  apply ne
  rw [← sub_eq_zero,← @inner_self_eq_zero ℂ,inner_sub_left,inner_sub_right,
    inner_sub_right,fixed,(U _).inner_map_map,flip]
  abel

theorem energy_positive (x : H) : ∀ᵐ p ∂(data h).μ x, 0 < p 0 := by
  filter_upwards [cone h x,no_origin h x] with p hp n
  refine hp.1.lt_of_ne fun eq => n ?_
  have z := hp.2
  rw [Wigner.interval,← eq] at z
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]

/-- One strictly future shell for every vector of the original action. -/
theorem sharp_mass : ∃ m : ℝ, 0 ≤ m ∧ ∀ x, ∀ᵐ p ∂(data h).μ x,
    0 < p 0 ∧ Wigner.interval p = -m^2 := by
  have c : Continuous Wigner.interval := by unfold Wigner.interval; fun_prop
  have i (q : ℚ) (A : Spinor) :
      move A ⁻¹' {p | Wigner.interval p < q} = {p | Wigner.interval p < q} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,move_apply,SpinFrame.interval]
  obtain ⟨a,x,n⟩ := h.nontrivial
  have nz : x ≠ 0 := fun z => n (by rw [z,map_zero])
  obtain ⟨p,hp⟩ := (data h).sharp _ c.measurable
    (fun q => invariant h (measurableSet_lt c.measurable measurable_const) (i q)) x nz
  refine ⟨√(-Wigner.interval p),Real.sqrt_nonneg _,fun y => ?_⟩
  filter_upwards [energy_positive h y,cone h y,hp y] with r e le eq
  rw [← eq,Real.sq_sqrt (neg_nonneg.mpr le.2),neg_neg]
  exact ⟨e,rfl⟩

end
end FromAxioms.SharpMass
