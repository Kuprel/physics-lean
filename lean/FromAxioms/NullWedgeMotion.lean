import FromAxioms.NullWedgeTranslation
import FromAxioms.CutBalance

/-!
# Affine motion of the free scalar along the wedge horizon

The null translation group is strongly continuous. The wedge modular
group rescales its parameter, with the normalization fixed by the
analytic continuation of the vacuum two-point function.
-/
namespace FromAxioms.NullWedge
noncomputable section
open WedgeWave WedgeTest WedgeCorrelation WedgeBoost WeylVacuum WedgeGroup
  CyclicIsometry CutEntropy MeasureTheory Complex
open scoped NNReal Real ComplexConjugate InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Spectrum} (V : Vacuum S H)

theorem inverse (t : ℝ) : (translateBy V t).symm = translateBy V (-t) := by
  ext x
  rw [LinearIsometryEquiv.symm_apply_eq,group,add_neg_cancel,origin]

theorem coefficients (s t : ℝ) (f g : Test) :
    ⟪translateBy V s (vector V f),translateBy V t (vector V g)⟫_ℂ =
      exp (-(cov S f f + cov S g g)/2 +
        ∫ p, (conj (packet f p 0) * packet g p 0) * character p (t-s) ∂S.μ) := by
  let b : ℝ≥0 := ⟨|s|+|t|,by positivity⟩
  let c : ℝ≥0 := ⟨b+s,by change 0 ≤ |s|+|t|+s; linarith [neg_le_abs s,abs_nonneg t]⟩
  let d : ℝ≥0 := ⟨b+t,by change 0 ≤ |s|+|t|+t; linarith [neg_le_abs t,abs_nonneg s]⟩
  rw [← (translateBy V b).inner_map_map,group,group,
    show (b:ℝ)+s = c from rfl,show (b:ℝ)+t = d from rfl,positive,positive,
    gram,overlap,together,together]
  congr 2
  unfold cov
  congr 1
  funext p
  rw [translate,translate,map_mul,conjugate]
  have e : character p (-(c:ℂ)) * character p d = character p (t-s) := by
    rw [character,character,character,← exp_add]
    change exp (I * _ * -((↑b+s:ℝ):ℂ) + I * _ * ((↑b+t:ℝ):ℂ)) = _
    push_cast
    congr 1
    ring
  rw [← e]
  ring

theorem strong (x : H) : Continuous (fun t => translateBy V t x) := by
  apply CyclicFlow.strong (translateBy V) (v:=vector V) V.cyclic _ x
  intro s f g
  simp_rw [coefficients]
  apply Continuous.cexp
  apply continuous_const.add
  apply continuous_of_dominated (bound:=fun p => ‖conj (packet f p 0) * packet g p 0‖)
  · intro t
    exact (finite_pair S f g).aestronglyMeasurable.mul
      (show Continuous (fun p => character p ((t:ℂ)-s)) by unfold character; fun_prop).aestronglyMeasurable
  · intro t
    apply ae_of_all
    intro p
    simp [character,norm_exp]
  · exact (finite_pair S f g).norm
  · apply ae_of_all
    intro p
    unfold character
    fun_prop

def translations : Stone.Flow H :=
  ⟨translateBy V, origin V, fun t u x => (group V t u x).symm, strong V⟩

theorem affine_pos (b : ℝ≥0) (s : ℝ) (x : H) :
    translateBy V b ((U V).U s x) = (U V).U s (translateBy V (CutEntropy.scale s*b) x) := by
  let c : ℝ≥0 := ⟨CutEntropy.scale s*b,
    mul_nonneg (Real.exp_pos _).le b.property⟩
  refine determine (a:=vector V) V.cyclic
    (A:=(((U V).U s).trans (translateBy V b)).toLinearIsometry)
    (B:=((translateBy V c).trans ((U V).U s)).toLinearIsometry) (fun f => ?_) x
  change translateBy V b ((U V).U s (vector V f)) =
    (U V).U s (translateBy V c (vector V f))
  rw [vacuum_vector,positive,positive,vacuum_vector,dilate b c]
  change CutEntropy.scale s * b = _
  simp [rapidity,CutEntropy.scale]

theorem affine (t s : ℝ) (x : H) :
    translateBy V t ((U V).U s x) = (U V).U s (translateBy V (CutEntropy.scale s*t) x) := by
  rcases le_total 0 t with ht|ht
  · exact affine_pos V ⟨t,ht⟩ s x
  apply (translateBy V (-t)).injective
  have e : ∀ y, translateBy V (-t) ((U V).U s y) =
      (U V).U s (translateBy V (CutEntropy.scale s * -t) y) :=
    affine_pos V ⟨-t,neg_nonneg.mpr ht⟩ s
  rw [group,neg_add_cancel,origin,e,mul_neg,group,neg_add_cancel,origin]

def motion : Motion H where
  Z := translateBy V
  M := (U V).U
  origin := origin V
  group := group V
  unit := (U V).zero
  affine := affine V

end
end FromAxioms.NullWedge
