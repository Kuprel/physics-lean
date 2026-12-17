import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Rev

/-!
# Splitting Lebesgue measure on a vector of times

Reversing the coordinates of the first block implements reversal of
a field word. All formulas include blocks of length zero.
-/
namespace FromAxioms.TimeBlocks
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {m n : ℕ} {α : Type*}

def reverse (a : Fin m → α) (i : Fin m) := a i.rev

theorem reverse_list (a : Fin m → α) :
    List.ofFn (reverse a) = (List.ofFn a).reverse := by
  apply List.ext_getElem (by simp)
  intro i h k
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  unfold reverse
  apply congrArg a
  apply Fin.ext
  simp only [Fin.val_rev,List.length_ofFn]
  omega

def permute (e : Fin m ≃ Fin m) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)

theorem preserving (e : Fin m ≃ Fin m) : MeasurePreserving (permute e) :=
  volume_preserving_arrowCongr' e _ (MeasurePreserving.id volume)

theorem reversed : MeasurePreserving (reverse (α := ℝ) (m := m)) := by
  exact preserving Fin.revPerm

def join (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (m+n) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.arrowCongr' finSumFinEquiv (MeasurableEquiv.refl ℝ))

theorem join_apply (a : Fin m → ℝ) (b : Fin n → ℝ) :
    join m n (a,b) = Fin.append a b := by
  funext i
  change (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm (a,b)
    (finSumFinEquiv.symm i) = _
  cases i using Fin.addCases with
  | left j => rw [finSumFinEquiv_symm_apply_castAdd,Fin.append_left]; rfl
  | right j => rw [finSumFinEquiv_symm_apply_natAdd,Fin.append_right]; rfl

theorem join_volume (m n : ℕ) : MeasurePreserving (join m n) :=
  (volume_preserving_arrowCongr' finSumFinEquiv (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ℝ))

def split (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (m+n) → ℝ) :=
  ((permute Fin.revPerm).prodCongr (MeasurableEquiv.refl _)).trans (join m n)

theorem split_apply (a : Fin m → ℝ) (b : Fin n → ℝ) :
    split m n (a,b) = Fin.append (reverse a) b :=
  join_apply _ _

theorem split_volume (m n : ℕ) : MeasurePreserving (split m n) :=
  (join_volume m n).comp ((preserving Fin.revPerm).prod (MeasurePreserving.id volume))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem gram {u : (Fin m → ℝ) → E} {v : (Fin n → ℝ) → E}
    (h : Integrable u volume) (k : Integrable v volume)
    (W : (Fin (m+n) → ℝ) → ℂ)
    (e : ∀ a b, W (Fin.append (reverse a) b) = ⟪u a,v b⟫_ℂ) :
    (∫ x, W x) = ⟪∫ a, u a, ∫ b, v b⟫_ℂ := by
  have j : Integrable (fun x : (Fin m → ℝ) × (Fin n → ℝ) => ⟪u x.1,v x.2⟫_ℂ)
      (volume.prod volume) := by
    exact h.op_fst_snd (op := fun x y => ⟪x,y⟫_ℂ) continuous_inner
      ⟨1,fun x y => by rw [one_mul]; exact norm_inner_le_norm _ _⟩ k
  have a (x : (Fin m → ℝ) × (Fin n → ℝ)) : W (split m n x) = ⟪u x.1,v x.2⟫_ℂ := by
    rw [← e,← split_apply]
  rw [← (split_volume m n).integral_comp' W]
  simp_rw [a]
  rw [Measure.volume_eq_prod,integral_prod _ j]
  simp_rw [integral_inner k]
  rw [← inner_conj_symm,← integral_inner h,← integral_conj]
  simp only [inner_conj_symm]

end
end FromAxioms.TimeBlocks
