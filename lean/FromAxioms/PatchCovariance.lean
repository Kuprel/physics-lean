import FromAxioms.GraphCovariance
import FromAxioms.LocalModularActions

/-!
# Transport from one reference cut

One instance of modular locality at the origin suffices for all cuts
and all embeddings of the pair of wedge factors. No choice of cocycles
has to be compatible between different patches.
-/
namespace FromAxioms.RelativeGraph.LocalActions
noncomputable section
open CutEntropy
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : Motion H} {B : Motion K} {M : ℝ → VonNeumannAlgebra H}
    {N : ℝ → VonNeumannAlgebra K} {a x : H} {t : ℝ} {J : H ≃ₗᵢ[ℂ] K}

def transport (p : LocalActions A M a x 0) (h : Matches J (M 0) (N t))
    (k : ∀ s y, J (A.M s y) = B.about t s (J y)) :
    LocalActions B N (J a) (J x) t where
  U s := (J.symm.trans (p.U s)).trans J
  V s := (J.symm.trans (p.V s)).trans J
  localU s := (h.opposite _).mpr (p.localU s)
  localV s := (h _).mpr (p.localV s)
  right s := by
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,p.right,
      ModularSpectrum.intertwine h]
  left s := by
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,p.left,
      ModularSpectrum.intertwine h.opposite]
  product s := by
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
      ← p.product,Motion.at_zero,k]

end
end FromAxioms.RelativeGraph.LocalActions

namespace FromAxioms.NullPatch
noncomputable section
open WedgeCorrelation WeylVacuum CyclicIsometry CutEntropy RelativeGraph
open scoped InnerProductSpace
variable {H G E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E) (Q : Product H G F)

omit [CompleteSpace H] [CompleteSpace G] in
theorem identify :
    ∃ J : E ≃ₗᵢ[ℂ] F, ∀ x y, J (P.pair x y) = Q.pair x y := by
  obtain ⟨J,h⟩ := extension _ (fun z : H × G => Q.pair z.1 z.2) P.total
    (fun i j => by rw [P.gram,Q.gram])
  have sur : Function.Surjective J := by
    change Function.Surjective J.toLinearMap
    apply LinearMap.range_eq_top.mp
    exact full Q.total J.isometry.isClosedEmbedding.isClosed_range (fun z => ⟨_,h z⟩)
  exact ⟨LinearIsometryEquiv.ofSurjective J sur,fun x y => h (x,y)⟩

theorem identify_cut (t : ℝ) :
    ∃ J : E ≃ₗᵢ[ℂ] F, Matches J (left V R P 0) (left V R Q t) ∧
      J (P.pair V.Ω R.Ω) = Q.pair V.Ω R.Ω ∧
      ∀ s y, J ((motion V R P).M s y) = (motion V R Q).about t s (J y) := by
  obtain ⟨I,h⟩ := identify P Q
  let J := I.trans (translation V Q t)
  have j (x y) : J (P.pair x y) = Q.pair (NullWedge.translateBy V t x) y := by
    rw [show J = I.trans (translation V Q t) from rfl,
      LinearIsometryEquiv.trans_apply,h,translate_pair]
  have w (f) : J.conjStarAlgEquiv (W (NullWedge.shifted V 0) R P f) =
      W (NullWedge.shifted V t) R Q f := by
    refine Q.ext fun x y => ?_
    have i : J.symm (Q.pair x y) = P.pair (NullWedge.translateBy V (-t) x) y := by
      rw [LinearIsometryEquiv.symm_apply_eq,j,NullWedge.group,add_neg_cancel,NullWedge.origin]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,i,action,j,action]
    change Q.pair (NullWedge.translateBy V t
      ((NullWedge.translateBy V 0).conjStarAlgEquiv (V.W f.1) _)) _ =
      Q.pair ((NullWedge.translateBy V t).conjStarAlgEquiv (V.W f.1) _) _
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,NullWedge.inverse,
      neg_zero,NullWedge.origin]
  refine ⟨J,?_,by rw [j,NullWedge.vacuum],?_⟩
  · intro T
    simp only [mem_left,← w,← map_mul,EmbeddingLike.apply_eq_iff_eq]
  intro s y
  have e : I ((boost V R P).U s y) = (boost V R Q).U s (I y) := by
    apply determine P.total (A:=(((boost V R P).U s).trans I).toLinearIsometry)
      (B:=(I.trans ((boost V R Q).U s)).toLinearIsometry) _ y
    rintro ⟨u,v⟩
    change I ((boost V R P).U s (P.pair u v)) = (boost V R Q).U s (I (P.pair u v))
    rw [boost_pair,h,h,boost_pair]
  change (motion V R Q).Z t (I ((boost V R P).U s y)) =
    (motion V R Q).Z t ((motion V R Q).M s
      ((motion V R Q).Z (-t) ((motion V R Q).Z t (I y))))
  rw [e,Motion.group,neg_add_cancel,Motion.origin]
  rfl

def AtOrigin : Prop := ∀ x, ‖x‖ = 1 →
  Nonempty (LocalActions (motion V R P) (left V R P) (P.pair V.Ω R.Ω) x 0)

theorem all_cuts (p : AtOrigin V R P) :
    LocalPowers (motion V R Q) (left V R Q) (Q.pair V.Ω R.Ω) := by
  intro t y hy
  obtain ⟨J,h,e,k⟩ := identify_cut V R P Q t
  have b := (p (J.symm y) ((J.symm.norm_map _).trans hy)).some.transport h k
  rw [LinearIsometryEquiv.apply_symm_apply,e] at b
  exact ⟨b⟩

end
end FromAxioms.NullPatch
