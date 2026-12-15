import FromAxioms.TomitaGraph
import FromAxioms.ImaginaryTime
import FromAxioms.CyclicIsometry

/-!
# Identifying the modular group on its full analytic domain

The operator Δ = S* S, defined independently of time translations, equals
the analytic generator U(−i). The forward implication uses the adjoint
pairing on the dense generators. Surjectivity of 1 + Δ and positivity of
U(−i) give equality of domains.
-/

namespace FromAxioms.ModularFlow
noncomputable section
open Stone ModularStrip ModularGraph ImaginaryTime TomitaGraph Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : Flow E} {v : J → E × E} {x w : E}

omit [CompleteSpace E] in
/-- A bound uniform over the entire orbit. -/
theorem orbit {a : ℕ → E} {b : E} (h : Tendsto a atTop (𝓝 b)) (U : Flow E) (x : E) :
    TendstoUniformly (fun n t => ⟪a n,U.U t x⟫_ℂ) (fun t => ⟪b,U.U t x⟫_ℂ) atTop := by
  refine uniform (b := fun n => ‖b - a n‖ * ‖x‖)
    (by simpa using (norm_diff h).mul_const ‖x‖) (fun n t => ?_)
  rw [← inner_sub_left]
  simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (b - a n) (U.U t x)

theorem dense_test {p : J → E} (hd : CyclicIsometry.Total p)
    (h : ∀ i, Boundary (fun t => ⟪p i,U.U t x⟫_ℂ) (fun t => ⟪p i,U.U t w⟫_ℂ)) :
    Imaginary U x w := by
  let S : Submodule ℂ E :=
    { carrier := {a | Boundary (fun t => ⟪a,U.U t x⟫_ℂ) (fun t => ⟪a,U.U t w⟫_ℂ)}
      zero_mem' := by simpa using Boundary.const (0 : ℂ)
      add_mem' := by
        intro a b ha hb
        simpa only [Set.mem_ofPred_eq,inner_add_left] using Boundary.add ha hb
      smul_mem' := by
        intro c a ha
        simpa only [Set.mem_ofPred_eq,inner_smul_left,smul_eq_mul] using Boundary.scale ha (conj c) }
  have hc : IsClosed (S : Set E) := by
    apply IsSeqClosed.isClosed
    intro u a hu ha
    exact Boundary.limit hu (orbit ha U x) (orbit ha U w)
  intro a
  change a ∈ S
  rw [CyclicIsometry.full hd hc h]
  exact Submodule.mem_top

theorem includes (hd : CyclicIsometry.Total (fun i => (v i).1))
    (hi : ∀ i t, (U.U t (v i).1,U.U t (v i).2) ∈ graph v)
    (hk : ∀ i j, KMS U (v i) (v j)) (h : Delta v x w) : Imaginary U x w := by
  obtain ⟨y,hy,form⟩ := h
  refine dense_test hd (fun i => ?_)
  obtain ⟨F,r,l,k⟩ := ModularGraph.extend v hk (generator_mem v i) hy
  refine ⟨F,r,l,fun t => ?_⟩
  have e : ⟪U.U (-t) (v i).1,w⟫_ℂ = ⟪y,U.U (-t) (v i).2⟫_ℂ := form _ (hi i (-t))
  simp only [k]
  rw [move U (v i).1 w,e,move,neg_neg]

/-- No restriction to a core in either direction. -/
theorem identity (hd : CyclicIsometry.Total (fun i => (v i).1))
    (hi : ∀ i t, (U.U t (v i).1,U.U t (v i).2) ∈ graph v)
    (hk : ∀ i j, KMS U (v i) (v j)) : Delta v x w ↔ Imaginary U x w := by
  refine ⟨includes hd hi hk,fun h => ?_⟩
  obtain ⟨a,ha⟩ := resolvent v (x+w)
  have e := h.sub (includes hd hi hk ha)
  rw [show w - (x + w - a) = -(x - a) by abel] at e
  have b := ImaginaryTime.positive e
  rw [inner_neg_right,Complex.neg_re] at b
  have s : (⟪x-a,x-a⟫_ℂ).re = ‖x-a‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have eq : x = a := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  rw [← eq,add_sub_cancel_left] at ha
  exact ha

end
end FromAxioms.ModularFlow
