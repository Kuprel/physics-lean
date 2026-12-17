import FromAxioms.PatchCuts
import FromAxioms.NegativeBand

/-!
# Translation continuation for arbitrary patch vectors

Pass from the Gaussian packets to all pairs of vectors using the
uniform bounds on the two edges of the strip.
-/

namespace FromAxioms.PositiveTranslation
noncomputable section
open CutEntropy ModularStrip NullWedge CyclicIsometry Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
   {J : Type*} {a : J → H} (Z : ℝ → UnitaryOp H)

def Both (x y : H) := Boundary (fun t => ⟪x,Z (radius t) y⟫_ℂ)
  (fun t => ⟪Z (radius t) x,y⟫_ℂ)

theorem continuous_edge {b : ℕ → H} {x : H} (h : Tendsto b atTop (𝓝 x)) (y : H) :
    TendstoUniformly (fun n t => ⟪b n,Z (radius t) y⟫_ℂ)
      (fun t => ⟪x,Z (radius t) y⟫_ℂ) atTop := by
  refine ModularGraph.uniform (b:=fun n => ‖x-b n‖*‖y‖)
    (by simpa using (ModularGraph.norm_diff h).mul_const ‖y‖) (fun n t => ?_)
  rw [← inner_sub_left]
  simpa only [LinearIsometryEquiv.norm_map] using
    norm_inner_le_norm (𝕜:=ℂ) (x-b n) (Z (radius t) y)

theorem continuous_edge' {b : ℕ → H} {x : H} (h : Tendsto b atTop (𝓝 x)) (y : H) :
    TendstoUniformly (fun n t => ⟪Z (radius t) (b n),y⟫_ℂ)
      (fun t => ⟪Z (radius t) x,y⟫_ℂ) atTop := by
  simp_rw [LinearIsometryEquiv.inner_map_eq_flip]
  exact continuous_edge (fun s => (Z s).symm) h y

theorem first [CompleteSpace H] (tot : Total a) (y : H) (b : ∀ i, Both Z (a i) y) (x : H) :
    Both Z x y := by
  let K : Submodule ℂ H :=
    { carrier := {u | Both Z u y}
      zero_mem' := by simpa [Both] using Boundary.const (0:ℂ)
      add_mem' := by
        intro u v hu hv
        simpa only [Set.mem_ofPred_eq,Both,map_add,inner_add_left] using
          Boundary.add (show Both Z u y from hu) (show Both Z v y from hv)
      smul_mem' := by
        intro c u hu
        simpa only [Set.mem_ofPred_eq,Both,map_smul,inner_smul_left,smul_eq_mul] using
          Boundary.scale (show Both Z u y from hu) (conj c) }
  have cl : IsClosed (K : Set H) := by
    apply IsSeqClosed.isClosed
    intro w u m h
    exact Boundary.limit (fun n => show Both Z (w n) y from m n)
      (continuous_edge Z h y) (continuous_edge' Z h y)
  change x ∈ K
  rw [full tot cl b]
  exact Submodule.mem_top

theorem extend [CompleteSpace H] (tot : Total a) (b : ∀ i j, Both Z (a i) (a j))
    (x y : H) : Both Z x y := by
  let K : Submodule ℂ H :=
    { carrier := {u | Both Z x u}
      zero_mem' := by simpa [Both] using Boundary.const (0:ℂ)
      add_mem' := by
        intro u v hu hv
        simpa only [Set.mem_ofPred_eq,Both,map_add,inner_add_right] using
          Boundary.add (show Both Z x u from hu) (show Both Z x v from hv)
      smul_mem' := by
        intro c u hu
        simpa only [Set.mem_ofPred_eq,Both,map_smul,inner_smul_right,smul_eq_mul] using
          Boundary.scale (show Both Z x u from hu) c }
  have cl : IsClosed (K : Set H) := by
    apply IsSeqClosed.isClosed
    intro w u m h
    apply Boundary.limit (fun n => show Both Z x (w n) from m n)
    · refine ModularGraph.uniform (b:=fun n => ‖x‖*‖u-w n‖)
        (by simpa using (ModularGraph.norm_diff h).const_mul ‖x‖) (fun n t => ?_)
      rw [← inner_sub_right,← map_sub]
      simpa only [LinearIsometryEquiv.norm_map] using
        norm_inner_le_norm (𝕜:=ℂ) x (Z (radius t) (u-w n))
    refine ModularGraph.uniform (b:=fun n => ‖x‖*‖u-w n‖)
      (by simpa using (ModularGraph.norm_diff h).const_mul ‖x‖) (fun n t => ?_)
    rw [← inner_sub_right]
    simpa only [LinearIsometryEquiv.norm_map] using
      norm_inner_le_norm (𝕜:=ℂ) (Z (radius t) x) (u-w n)
  change y ∈ K
  rw [full tot cl (fun j => first Z tot (a j) (fun i => b i j) x)]
  exact Submodule.mem_top

end
end FromAxioms.PositiveTranslation

namespace FromAxioms.NullPatch
noncomputable section
open WedgeCorrelation WeylVacuum PositiveTranslation ModularStrip
open scoped InnerProductSpace

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

theorem continuation (x y : E) : Both (motion V R P).Z x y := by
  change Both (translation V P) x y
  apply PositiveTranslation.extend _ (P.total_pair (a:=vector V) (b:=vector R) V.cyclic R.cyclic)
  rintro ⟨f,g⟩ ⟨u,v⟩
  simp only [Both,translate_pair,NullWedge.positive,P.gram,gram]
  exact multiply (NullWedge.boundary S f u) (Boundary.const _)

end
end FromAxioms.NullPatch
