import math.RegisterCalibration
import math.IdlePorts
import math.LocalGates

/-!
# From an exchange on product probes to an exchange of table entries

Only the two bit charts have to agree. The pair state space and the
sets of effects are arbitrary. No assumption on larger registers enters.
-/
namespace Theory.RegisterExchange
noncomputable section
open Matrix StateCount ManyTables ManyBitPauli PairWigner PairGates
open StateAutomorphisms ModelOperations KadisonWigner LocalExperiments
open TableLocality LocalTableActions
open scoped ComplexOrder Kronecker TensorProduct

variable {F : ℕ → StateCount.System} {T : Tables F} {b : Sites F}
  {D : PairFromModel.Changes} {J : Chart}
local notation "V" => StateCount.System.Space (F 2)
local notation "W" => StateCount.System.Space (F 4)

/-- The request need only exchange independent preparations. -/
def RequestsSwap (D : PairFromModel.Changes) (J : Chart) : Prop :=
  ∃ R ∈ D, ∀ A ∈ densities (Fin 2), ∀ B ∈ densities (Fin 2),
    R (point J (A ⊗ₖ B)) = point J (B ⊗ₖ A)

theorem of_flip (hf : StarGates.flipGate ∈ available D J) : RequestsSwap D J := by
  obtain ⟨_,R,hr,act⟩ := hf
  refine ⟨R,hr,fun A ha B hb => ?_⟩
  rw [act _ (PairGroup.product_mem ha hb)]
  apply congrArg
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [conjN_apply,StarGates.flipGate,Matrix.mul_apply,mul_ite,mul_comm]

theorem pair_entry (a : Fin 2 → BitMat) (B : Mat) (i j : Bits 2) :
    place (show (0 : Fin 2) ≠ 1 by decide) (others 0 1 a) B i j =
      B (i 0,i 1) (j 0,j 1) := by
  let _ : IsEmpty {k : Fin 2 // k ≠ 0 ∧ k ≠ 1} := ⟨by
    rintro ⟨k,hk,hk'⟩
    fin_cases k <;> contradiction⟩
  simp [place,others,RegisterPair.separate]

theorem placed_inj (a : Fin 2 → BitMat) :
    Function.Injective (place (show (0 : Fin 2) ≠ 1 by decide) (others 0 1 a)) := by
  intro A B e
  ext ⟨i,j⟩ ⟨k,l⟩
  have h := congrArg (fun C : Register 2 => C ![i,j] ![k,l]) e
  simp only [pair_entry] at h
  exact h

theorem exchange_of_request {O : Operations W} (same : b 1 = b 0)
    (request : RequestsSwap D J) (localPair : LocalUse T b 1 D J O) :
    ∃ σ ∈ O.changes, ∀ z, table T (σ z) = TensorProduct.comm ℝ V V (table T z) := by
  have ne : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨R,hr,swap⟩ := request
  obtain ⟨σ,hσ,act⟩ := localPair 1 ne R hr
  let e := LinearEquiv.ofBijective (table T)
    ⟨System.injective _ (lastTable T 0).separates,(lastTable T 0).onto⟩
  let f := e.symm.toLinearMap ∘ₗ (TensorProduct.comm ℝ V V).toLinearMap ∘ₗ table T
  have ef (z) : table T (f z) = TensorProduct.comm ℝ V V (table T z) :=
    e.apply_symm_apply _
  suffices σ = f by exact ⟨σ,hσ,this.symm ▸ ef⟩
  apply RegisterCalibration.routing T b (n := 1)
  intro a ha z hz
  obtain ⟨x,hx⟩ := (b 0).surjective ⟨a 0,QuantumCone.hermitian_mem_span (ha 0).1.isHermitian⟩
  obtain ⟨y,hy⟩ := (b 0).surjective ⟨a 1,QuantumCone.hermitian_mem_span (ha 1).1.isHermitian⟩
  have ex : table T z = x ⊗ₜ[ℝ] y := by
    obtain ⟨w,hw⟩ := (lastTable T 0).onto (x ⊗ₜ[ℝ] y)
    suffices z = w by rw [this]; exact hw
    apply matrix_injective T b 1
    rw [hz]
    ext i j
    rw [piKron_apply,Fin.prod_univ_two,split_entry T b hw]
    change _ = (b 0 x).val (i 0) (j 0) * (b 1 y).val (i 1) (j 1)
    rw [same,hx,hy]
  have ey : (lastTable T 0).table (f z) = y ⊗ₜ[ℝ] x := by
    change table T (f z) = _
    rw [ef,ex,TensorProduct.comm_tmul]
  rw [act a ha _ (PairGroup.product_mem (ha 1) (ha 0)) (swap _ (ha 0) _ (ha 1)) _ hz]
  ext i j
  rw [pair_entry,split_entry T b ey]
  change _ = (b 0 y).val (i 0) (j 0) * (b 1 x).val (i 1) (j 1)
  rw [same,hx,hy]
  rfl

/-- Both directions use the same physical swap on the original tables. -/
theorem ports_iff (L : QuantumTheory.Family F) (same : b 1 = b 0)
    (request : RequestsSwap D J) (localPair : LocalUse T b 1 D J (L 4)) :
    First T L ↔ RightIdle T L := by
  obtain ⟨σ,hs,swap⟩ := exchange_of_request same request localPair
  refine ⟨fun h => via_swap T L h hs swap,?_⟩
  intro right g hg
  obtain ⟨f,hf,H⟩ := right g hg
  refine ⟨σ ∘ₗ f ∘ₗ σ,(L 4).changes.mul_mem hs ((L 4).changes.mul_mem hf hs),fun z => ?_⟩
  change table T (σ (f (σ z))) = TensorProduct.map g LinearMap.id (table T z)
  rw [swap,H,swap]
  generalize table T z = t
  induction t with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add,ha,hb]

end
end Theory.RegisterExchange
