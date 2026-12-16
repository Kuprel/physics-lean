import FromAxioms.RegisterCalibration
import FromAxioms.ReconstructionInputs

/-!
# Register calibration from outcome probabilities

The laboratory records a normalized list of probabilities. Agreement on
product probes fixes the real diagonal of the reconstructed matrix on
the whole state span. Summing those probabilities fixes the weight.
-/
namespace FromAxioms.RegisterReadout
noncomputable section
open StateCount ManyTables ManyBitPauli RegisterCalibration
open Laboratory Reconstruction WeightedReachability SourceNode

variable {F : ℕ → StateCount.System} (T : Tables F) (b : Sites F) {n : ℕ}

local notation "E" => StateCount.System.Space (F (size n))
local notation "M" => Register (n+1)

def output (C : E →ₗ[ℝ] M) (i : Bits (n+1)) : Module.Dual ℝ E :=
  Complex.reCLM.toLinearMap.comp ((Matrix.entryLinearMap ℝ ℂ i i).comp C)

/-- No agreement on unobserved matrix entries is required. -/
theorem diagonal (C : E →ₗ[ℝ] M)
    (agree : Products T b (n := n) fun x =>
      ∀ i, (C x i i).re = (matrix T b n x i i).re) (x : E) (i : Bits (n+1)) :
    (C x i i).re = (matrix T b n x i i).re := by
  have eq : output C i = output (matrix T b n) i :=
    scalar_ext T b (n := n) (fun a ha x hx => agree a ha x hx i)
  exact LinearMap.congr_fun eq x

theorem read (O : ModelOperations.Operations E) (C : E →ₗ[ℝ] M)
    (record : SourceNode.A6 O C)
    (agree : Products T b (n := n) fun x =>
      ∀ i, (C x i i).re = (matrix T b n x i i).re) :
    SourceNode.A6 O (matrix T b n) := by
  intro p hp
  obtain ⟨e,he,read⟩ := record p hp
  refine ⟨e,he,fun x hx => ?_⟩
  simp only [read x hx,diagonal T b C agree x]

theorem total (w : Apart.Weight (F (size n))) (C : E →ₗ[ℝ] M)
    (norm : ∀ x ∈ Apart.base w, ∑ i, (C x i i).re = 1)
    (agree : Products T b (n := n) fun x =>
      ∀ i, (C x i i).re = (matrix T b n x i i).re) :
    w.total = weight T b n := by
  apply LinearMap.ext_on (base_spans w)
  intro x hx
  change w.total x = (matrix T b n x).trace.re
  rw [hx.2,← norm x hx,Matrix.trace,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => diagonal T b C agree x i

variable {U : Tomography F} {L : Labs U} (D : Dynamics L)

/-- A3, A6 and A14 supply the circuit and routing clauses. Neither
closure of the effects nor an extra test-mixture axiom occurs here. -/
theorem equipment (G : PairFromModel.Changes) (J : PairWigner.Chart)
    (C : ∀ n, (F (size n)).Space →ₗ[ℝ] Register (n+1))
    (norm : ∀ n, 1 ≤ n → ∀ x ∈ (observed D (size n)).states, ∑ i, (C n x i i).re = 1)
    (agree : ∀ n, 1 ≤ n → Products T b (n := n) fun x =>
      ∀ i, (C n x i i).re = (matrix T b n x i i).re)
    (a3 : ∀ n, 1 ≤ n → A3 (observed D (size n)))
    (a6 : ∀ n, 1 ≤ n → A6 (observed D (size n)) (C n))
    (a14 : A14 T (observed D) b G J) :
    MeasurementMixtures.Equipment T b G J (observed D) where
  states n hn := by
    have eq := total T b (L.tests (size n)).weight (C n) (norm n hn) (agree n hn)
    change Apart.base (L.tests (size n)).weight = _
    rw [Apart.base,ManyTables.preparations,eq]
  read n hn := read T b _ (C n) (a6 n hn) (agree n hn)
  before := a3
  pair := a14

end
end FromAxioms.RegisterReadout
