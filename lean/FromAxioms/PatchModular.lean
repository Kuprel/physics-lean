import FromAxioms.PatchWeyl

/-!
# Modular flow on a decomposed null plane

Both factors boost, including the factor whose cut does not move.
The product KMS identity on Weyl vectors extends to the modular
operator of the full von Neumann algebra.
-/
namespace FromAxioms.NullPatch
noncomputable section
open WedgeTest WedgeBoost WedgeCorrelation WeylVacuum ModularStrip ModularGraph
  ImaginaryTime CyclicIsometry RelativeGraph
open scoped InnerProductSpace

theorem multiply {f g u v : ℝ → ℂ} (h : Boundary f g) (k : Boundary u v) :
    Boundary (fun t => f t * u t) (fun t => g t * v t) := by
  obtain ⟨F,hF,l,r⟩ := h
  obtain ⟨G,hG,a,b⟩ := k
  refine ⟨fun z => F z * G z,⟨⟨hF.hol.differentiableOn.mul hG.hol.differentiableOn,
    hF.hol.continuousOn.mul hG.hol.continuousOn⟩,?_⟩,
    fun t => by simp only [l,a],fun t => by simp only [r,b]⟩
  obtain ⟨p,hp⟩ := hF.bound
  obtain ⟨q,hq⟩ := hG.bound
  exact ⟨p*q,fun z hz => (norm_mul _ _).le.trans (mul_le_mul (hp z hz)
    (hq z hz) (norm_nonneg _) ((norm_nonneg _).trans (hp z hz)))⟩

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

def boost := P.flow (WedgeGroup.U V) (WedgeGroup.U R)

theorem boost_pair (t : ℝ) (x : H) (y : G) :
    (boost V R P).U t (P.pair x y) = P.pair ((WedgeGroup.U V).U t x)
      ((WedgeGroup.U R).U t y) := P.join_pair _ _ _ _

def orbit := VacuumAlgebra.pair (P.pair V.Ω R.Ω) ∘ W V R P

theorem invariant (f : Test × Test) (t : ℝ) :
    ((boost V R P).U t (orbit V R P f).1,(boost V R P).U t (orbit V R P f).2) ∈
      graph (orbit V R P) := by
  have e := generator_mem (orbit V R P) (act (rapidity t) f.1,act (rapidity t) f.2)
  simp only [orbit,Function.comp_apply,VacuumAlgebra.pair,adj,action,boost_pair,
    Prod.fst_neg,Prod.snd_neg] at e ⊢
  have v (a : Test) : (WedgeGroup.U V).U t (V.W a V.Ω) =
      V.W (act (rapidity t) a) V.Ω := WedgeGroup.vacuum_vector V t a
  have w (a : Test) : (WedgeGroup.U R).U t (R.W a R.Ω) =
      R.W (act (rapidity t) a) R.Ω := WedgeGroup.vacuum_vector R t a
  simpa only [v,w,act_neg] using e

theorem kms (f g : Test × Test) :
    KMS (boost V R P) (orbit V R P f) (orbit V R P g) := by
  simpa only [KMS,orbit,Function.comp_apply,VacuumAlgebra.pair,adj,action,boost_pair,
    Prod.fst_neg,Prod.snd_neg,P.gram,V.adj,R.adj] using!
    multiply (WedgeGroup.generators V f.1 g.1) (WedgeGroup.generators R f.2 g.2)

theorem identity (x w : E) :
    VacuumAlgebra.modular (P.pair V.Ω R.Ω) (right V R P) x w ↔
      Imaginary (boost V R P) x w := by
  rw [right,VacuumAlgebra.modular_eq]
  exact ModularFlow.identity (v:=orbit V R P) (total V R P) (invariant V R P) (kms V R P)

theorem separating {A : E →L[ℂ] E} (ha : A ∈ right V R P)
    (hz : A (P.pair V.Ω R.Ω) = 0) : A = 0 := by
  have z {B : E →L[ℂ] E} (hb : B ∈ right V R P) (h : B (P.pair V.Ω R.Ω) = 0) :
      star B (P.pair V.Ω R.Ω) = 0 := by
    apply TomitaGraph.separating (orbit V R P) (kms V R P)
    rw [← h]
    exact VacuumAlgebra.graph_mem (generators V R P) _ hb
  have k (f : Test × Test) : A (W V R P f (P.pair V.Ω R.Ω)) = 0 := by
    have e := z (mul_mem (VacuumAlgebra.gen (generators V R P) (-f)) (star_mem ha))
      (by rw [mul_apply_eq_comp,z ha hz,map_zero])
    rwa [star_mul,star_star,adj,neg_neg,mul_apply_eq_comp] at e
  have s := full (total V R P) (S:=LinearMap.ker A.toLinearMap) A.isClosed_ker k
  exact ContinuousLinearMap.ext fun x => (show x ∈ LinearMap.ker A.toLinearMap by
    rw [s]; exact Submodule.mem_top)

theorem cyclic_both :
    Cyclic (right V R P).toStarSubalgebra (P.pair V.Ω R.Ω) ∧
      Cyclic (right V R P).commutant.toStarSubalgebra (P.pair V.Ω R.Ω) := by
  have a : Total (fun A : right V R P => A.val (P.pair V.Ω R.Ω)) :=
    fun x hx => total V R P x (fun f => hx ⟨_,VacuumAlgebra.gen (generators V R P) f⟩)
  have b := commutant_total (M:=right V R P) (a:=P.pair V.Ω R.Ω)
    (fun _ h => separating V R P h)
  refine ⟨cyclic_of_total a b,cyclic_of_total b ?_⟩
  rw [VonNeumannAlgebra.commutant_commutant]
  exact a

end
end FromAxioms.NullPatch
