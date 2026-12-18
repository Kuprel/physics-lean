import math.HermiteBasis

/-!
# The self-adjoint closure of the oscillator on Schwartz functions
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

open Stone SchrodingerMath

def testOperator (s m w : ℝ) : S →L[ℂ] S :=
  (-(s:ℂ)^2 / (2*m)) • (D.comp D) + ((m:ℂ)*w^2/2) • (X.comp X)

theorem test_formula (s m w : ℝ) (f : S) (x : ℝ) :
    testOperator s m w f x =
      -(s:ℂ)^2 / (2*m) * iteratedDeriv 2 f x + (m:ℂ)*w^2/2 * x^2 * f x := by
  change differential s m w f x = _
  simp only [differential,add_apply,smul_apply,smul_eq_mul,coord,iteratedDeriv_succ,
    iteratedDeriv_zero]
  change _ * deriv (deriv f) x + _ = _
  ring

theorem derivative {G : Stone.Flow H} {x y : H} (h : (x,y) ∈ (generator G).graph) :
    HasDerivAt (fun t => G.U t x) (-I • y) 0 := by
  obtain ⟨u,hu,hv⟩ := (LinearPMap.mem_graph_iff _).mp h
  change u.val = x at hu
  change generator G u = y at hv
  rw [← hu,← hv]
  exact at_zero G u

variable {s m w : ℝ} (hs : 0 < s) (hm : 0 < m) (hw : 0 < w)

theorem closure_eq : closure (testGraph (testOperator s m w)) =
    ((hamiltonian hs hm hw).graph : Set (H × H)) ∧ IsSelfAdjoint (hamiltonian hs hm hw) := by
  let ha := width_pos hs hm hw
  let G := diagonal ha (energy s w)
  let A := testOperator s m w
  let f (i : ℕ × ℂ) := i.2 • hermite ha i.1
  let u (i) := j (f i)
  let v (i) := j (A (f i))
  have ht : CyclicIsometry.Total u := by
    intro x hx
    apply total ha
    intro n
    simpa only [u,f,one_smul] using hx (n,1)
  have hd (i) : HasDerivAt (fun t => G.U t (u i)) (-I • v i) 0 :=
    derivative (on_tests hs hm hw (f i))
  have hi (i : ℕ × ℂ) (t : ℝ) : ∃ k, u k = G.U t (u i) := by
    refine ⟨(i.1, i.2 * Multiplier.phase (energy s w i.1) t),?_⟩
    simp only [u,f,map_smul]
    rw [← smul_smul,← action ha (energy s w) t i.1]
  have he := StoneCore.graph_closed_span G u v ht hd hi
  refine ⟨Set.Subset.antisymm ?_ ?_,self_adjoint G⟩
  · apply closure_minimal _ (self_adjoint G).isClosed
    rintro _ ⟨x,rfl⟩
    exact on_tests hs hm hw x
  let L := j.toLinearMap.prod (j.toLinearMap.comp A.toLinearMap)
  have hl : testGraph A = (L.range : Set (H × H)) := (LinearMap.coe_range L).symm
  change ((generator G).graph : Set _) ⊆ closure (testGraph A)
  rw [hl,← he,Submodule.topologicalClosure_coe]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨f i,rfl⟩


end
end Theory.Oscillator
