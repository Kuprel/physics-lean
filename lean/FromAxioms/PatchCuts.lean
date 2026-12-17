import FromAxioms.PatchModular
import FromAxioms.NullWedgeReduction

/-!
# Moving the cut on just one transverse patch

The null translation acts as the identity on the complement. The
modular action is proved on the tensor product for every translated
cut. No product restriction is made on the excited state.
-/
namespace FromAxioms.NullPatch
noncomputable section
open WedgeTest WedgeCorrelation WeylVacuum CutEntropy RelativeGraph
open scoped InnerProductSpace ClosedSubmodule NNReal

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

def translation (t : ℝ) := P.join (NullWedge.translateBy V t) (LinearIsometryEquiv.refl ℂ G)

omit [CompleteSpace G] in
theorem translate_pair (t : ℝ) (x : H) (y : G) :
    translation V P t (P.pair x y) = P.pair (NullWedge.translateBy V t x) y :=
  P.join_pair _ _ _ _

omit [CompleteSpace G] in
theorem continuous (x : E) : Continuous (fun t => translation V P t x) := by
  refine CyclicFlow.strong _ P.total ?_ x
  rintro s ⟨u,v⟩ ⟨w,z⟩
  simp only [translate_pair,P.gram]
  exact (continuous_const.inner (NullWedge.strong V w)).mul continuous_const

def motion : Motion E where
  Z := translation V P
  M := (boost V R P).U
  origin := by
    refine P.eq_unitary (B:=LinearIsometryEquiv.refl ℂ E) (fun x y => ?_)
    rw [translate_pair,NullWedge.origin]
    rfl
  group t u := by
    refine P.eq_unitary (A:=(translation V P u).trans (translation V P t))
      (B:=translation V P (t+u)) (fun x y => ?_)
    rw [LinearIsometryEquiv.trans_apply,translate_pair,translate_pair,
      translate_pair,NullWedge.group]
  unit := (boost V R P).zero
  affine t s := by
    refine P.eq_unitary (A:=((boost V R P).U s).trans (translation V P t))
      (B:=(translation V P (scale s*t)).trans ((boost V R P).U s)) (fun x y => ?_)
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,boost_pair,
      translate_pair,translate_pair,boost_pair,NullWedge.affine]

theorem fixed (t : ℝ) : (motion V R P).Z t (P.pair V.Ω R.Ω) = P.pair V.Ω R.Ω := by
  change translation V P t _ = _
  rw [translate_pair,NullWedge.vacuum]

def wedge (t : ℝ) := right (NullWedge.shifted V t) R P
def left (t : ℝ) := (wedge V R P t).commutant

theorem boost_at (t s : ℝ) (z : E) :
    (boost (NullWedge.shifted V t) R P).U s z = (motion V R P).about t s z := by
  refine P.eq_unitary (A:=(boost (NullWedge.shifted V t) R P).U s)
    (B:=(motion V R P).about t s) (fun x y => ?_) z
  change _ = translation V P t ((boost V R P).U s (translation V P (-t) (P.pair x y)))
  rw [boost_pair,translate_pair,boost_pair,translate_pair,NullWedge.boost_at]
  rfl

theorem modular (t : ℝ) (x w : E) :
    VacuumAlgebra.modular (P.pair V.Ω R.Ω) (wedge V R P t) x w ↔
      ∀ a : E, ModularStrip.Boundary
        (fun s => ⟪a,(motion V R P).about t s x⟫_ℂ)
        (fun s => ⟪a,(motion V R P).about t s w⟫_ℂ) := by
  simpa only [ImaginaryTime.Imaginary,boost_at] using!
    identity (NullWedge.shifted V t) R P x w

theorem cyclic (t : ℝ) : Cyclic (left V R P t).toStarSubalgebra (P.pair V.Ω R.Ω) :=
  (cyclic_both (NullWedge.shifted V t) R P).2

theorem opposite (t : ℝ) :
    Cyclic (left V R P t).commutant.toStarSubalgebra (P.pair V.Ω R.Ω) := by
  rw [left,VonNeumannAlgebra.commutant_commutant]
  exact (cyclic_both (NullWedge.shifted V t) R P).1

theorem mem_left (t : ℝ) (B : E →L[ℂ] E) :
    B ∈ left V R P t ↔ ∀ f, W (NullWedge.shifted V t) R P f * B =
      B * W (NullWedge.shifted V t) R P f := by
  rw [left,VonNeumannAlgebra.mem_commutant_iff]
  refine ⟨fun h f => h _ (VacuumAlgebra.gen (generators _ R P) f),?_⟩
  intro h T ht
  apply Eq.symm
  apply ((VacuumAlgebra.mem (generators _ R P)).mp ht) B
  rintro _ ⟨f,rfl⟩
  exact h f

theorem growing : Monotone (fun t => (left V R P t).toStarSubalgebra) := by
  intro t u h B hb
  let b : ℝ≥0 := ⟨u-t,sub_nonneg.mpr h⟩
  have e : u = t+b := by change u = t + (u-t); ring
  apply (mem_left V R P u B).mpr
  rintro ⟨f,g⟩
  have w : W (NullWedge.shifted V u) R P (f,g) =
      W (NullWedge.shifted V t) R P (NullWedge.advance b f,g) := by
    refine P.ext fun x y => ?_
    simp only [action,e,NullWedge.weyl_later]
  rw [w]
  exact (mem_left V R P t B).mp hb _

theorem backwards (t : ℝ) : (motion V R P).Backward (left V R P t) := by
  intro B hb s hs
  apply growing V R P (show s+t ≤ t by linarith)
  apply (mem_left V R P (s+t) _).mpr
  have inv : (translation V P s).symm = translation V P (-s) := by
    ext z
    rw [LinearIsometryEquiv.symm_apply_eq]
    change z = (motion V R P).Z s ((motion V R P).Z (-s) z)
    rw [Motion.group,add_neg_cancel,Motion.origin]
  have m : (motion V R P).move B s = (translation V P s).conjStarAlgEquiv B := by
    apply ContinuousLinearMap.ext
    intro z
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,inv]
    rfl
  intro f
  have w : (translation V P s).conjStarAlgEquiv (W (NullWedge.shifted V t) R P f) =
      W (NullWedge.shifted V (s+t)) R P f := by
    refine P.ext fun x y => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,inv,translate_pair,
      action,translate_pair,action,← NullWedge.covariance,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,NullWedge.inverse]
  rw [m,← w,← map_mul,← map_mul,(mem_left V R P t B).mp hb f]

def graphs := RelativeGraph.family (A:=left V R P) (growing V R P) (P.pair V.Ω R.Ω)
  (norm_vacuum V R P) (cyclic V R P)

end
end FromAxioms.NullPatch
