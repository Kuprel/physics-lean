import math.ReversibleModels
import math.WeightedConsequences
import math.CalibratedTables

namespace Theory.FiniteData
open Set StateCount QuantumTheory Products Apart ConicReadings
noncomputable section

variable {F : ℕ → System.{0}} {O : Family F} {d : FiniteData F} {a b : ℕ}

namespace Trial
variable (t : Trial O d a b) (baseLaw : WeightedPreparations O d)
  (binary : ∀ n, BinaryTests (O n) (d.total n))

include t baseLaw binary in
theorem total :
    ∀ z, d.total b (slice (d.table a b z) (d.total a)) = d.total (a*b) z := by
  let joint := (d.total b).comp (forward d b (d.total a))
  suffices h : joint = d.total (a*b) from fun x => DFunLike.congr_fun h x
  apply OperationModels.normalized_of_spanning (baseLaw.spans (a*b))
  intro z hz
  let Z : (O (a*b)).states := ⟨z,hz⟩
  exact (t.marginal_left (binary b).1 (baseLaw.unit b) Z ⟨_,(binary a).1⟩).trans
    ((baseLaw.unit a _ (t.E.left Z).property).trans (baseLaw.unit (a*b) z hz).symm)

include t baseLaw in
theorem positive {z : (F (a*b)).Space} (hz : z ∈ (F (a*b)).cone)
    {e : Module.Dual ℝ (F a).Space} (he : e ∈ (O a).effects)
    {f : Module.Dual ℝ (F b).Space} (hf : f ∈ (O b).effects) :
    0 ≤ f (slice (d.table a b z) e) := by
  apply ConicReadings.nonneg (weight O d baseLaw (a*b)) (f.comp (forward d b e)) _ hz
  intro x hx
  let u : (O (a*b)).states := ⟨x,(baseLaw (a*b)).2.1.symm ▸ hx⟩
  exact (t.E.yes u ⟨e,he⟩ ⟨f,hf⟩).1.trans_eq (t.joint _ _ _)

include t baseLaw binary in
theorem local_separation (inj : Function.Injective t.E.read) :
    Separates (A := F a) (O a).effects := by
  apply ConicReadings.separates (weight O d baseLaw a) (binary a).1
  intro x hx y hy eq
  let u : (O a).states := ⟨x,(baseLaw a).2.1.symm ▸ hx⟩
  let v : (O a).states := ⟨y,(baseLaw a).2.1.symm ▸ hy⟩
  refine congrArg Subtype.val (inj (a₁ := u) (a₂ := v) ?_)
  funext e
  exact (t.first u e).trans ((eq _ e.property).trans (t.first v e).symm)

end Trial
end
end Theory.FiniteData
