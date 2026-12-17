import FromAxioms.LightFrontAction

/-!
# The Weyl operators of an actual null cut

The algebra is characterized by all displacements with real data in
the translated subspace. This description is independent of the
orthogonal-coordinate choices used to construct a tensor product.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open ScalarPlane CyclicIsometry

namespace Cut

def form : One →+ One →+ ℂ where
  toFun x := AddMonoidHom.mk' (fun y => ⟪x,y⟫_ℂ) (inner_add_right x)
  map_zero' := AddMonoidHom.ext fun y => inner_zero_left y
  map_add' x y := AddMonoidHom.ext fun z => inner_add_left x y z

theorem herm (x y) : form y x = conj (form x y) := (inner_conj_symm (𝕜:=ℂ) y x).symm

variable (C : Cut)

theorem weyl_exists (u : One) : ∃ V : States C.space →ₗᵢ[ℂ] States C.space,
    ∀ x, V (C.coherent x) = WeylConstruction.phase form u x • C.coherent (u+x) :=
  extension C.coherent _ C.coherent_total
    (WeylConstruction.shift form herm C.coherent C.coherent_inner u)

def W (u : One) : States C.space →L[ℂ] States C.space :=
  (C.weyl_exists u).choose.toContinuousLinearMap

theorem W_apply (u x : One) :
    C.W u (C.coherent x) = exp (-I * (⟪u,x⟫_ℂ).im) • C.coherent (u+x) := by
  exact ((C.weyl_exists u).choose_spec x).trans
    (by rw [WeylConstruction.phase_eq form herm];rfl)

theorem W_cont (x : One) : Continuous (fun u => C.W u (C.coherent x)) := by
  simp only [C.W_apply]
  have a : Continuous (fun u : One => exp (-I * (⟪u,x⟫_ℂ).im)) := by fun_prop
  exact a.smul (C.coherent_cont.comp (continuous_id.add continuous_const))

theorem W_adj (u : One) : (C.W u).adjoint = C.W (-u) := by
  have inv : C.W u * C.W (-u) = 1 := by
    apply WeylConstruction.determine C.coherent C.coherent_total
    intro x
    change C.W u (C.W (-u) (C.coherent x)) = C.coherent x
    rw [C.W_apply,map_smul,C.W_apply,smul_smul,← exp_add,
      inner_add_right,inner_neg_left,inner_neg_right,neg_im,add_im,neg_im,
      show (⟪u,u⟫_ℂ).im = 0 from inner_self_im (𝕜:=ℂ) u]
    simp only [neg_zero,zero_add,ofReal_neg,mul_neg,neg_add_cancel,exp_zero,one_smul,
      add_neg_cancel_left]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h : C.W u (C.W (-u) x) = x := DFunLike.congr_fun inv x
  calc
    _ = ⟪C.W u y,C.W u (C.W (-u) x)⟫_ℂ := by rw [h]
    _ = _ := (C.weyl_exists u).choose.inner_map_map _ _

theorem eq_W {m : ℝ} (q : Split m C.space) (f : Test × Test) :
    q.W f = C.W (q.packet f) := by
  apply WeylConstruction.determine q.vector q.total
  intro g
  rw [q.action,pairing,C.W_apply,Split.shift,← q.add,q.project_eq]
  rfl

theorem commutes (T : States C.space →L[ℂ] States C.space) (u : One) :
    C.W u * T = T * C.W u ↔ ∀ x y,
      ⟪C.W (-u) (C.coherent x),T (C.coherent y)⟫_ℂ =
        ⟪C.coherent x,T (C.W u (C.coherent y))⟫_ℂ := by
  have e (x y) :
      ⟪C.W (-u) (C.coherent x),T (C.coherent y)⟫_ℂ =
        ⟪C.coherent x,(C.W u * T) (C.coherent y)⟫_ℂ := by
    rw [← C.W_adj,ContinuousLinearMap.adjoint_inner_left]
    rfl
  constructor
  · intro h x y
    rw [e,h];rfl
  intro h
  apply WeylConstruction.determine C.coherent C.coherent_total
  intro y
  apply sub_eq_zero.mp
  apply C.coherent_total
  intro x
  rw [inner_sub_right,← e,h]
  exact sub_self _

theorem commutes_closed (T : States C.space →L[ℂ] States C.space) :
    IsClosed {u | C.W u * T = T * C.W u} := by
  simp only [C.commutes T,Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (((C.W_cont x).comp continuous_neg).inner continuous_const)
      (continuous_const.inner (T.continuous.comp (C.W_cont y)))

end Cut

end
end FromAxioms.LightFront
