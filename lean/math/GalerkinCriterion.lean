import math.GalerkinClosedTests

/-!
# A weak-evolution characterization of a Stone generator core

For a time-independent test map, bounded weak well-posedness with
contractive existence is equivalent to the test pairs forming a
core for a unitary group's generator. The map may be specified
before its linearity and skew-symmetry have been proved.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Complex Submodule Stone
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {B : D → H} {ψ : ℝ → H} {F : Flow H}
  (a : (testGraph B).topologicalClosure = (generator F).graph)
include a

theorem Equation.conserved (h : Equation (fun _ => B) ψ) (b : Bounded ψ)
    (y : (generator F).domain) (s t : ℝ) :
    ⟪ψ t,F.U t y.val⟫_ℂ = ⟪ψ s,F.U s y.val⟫_ℂ := by
  have r (u : ℝ) : HasDerivAt (fun v => ⟪ψ v,F.U v y.val⟫_ℂ) 0 u := by
    have g : (F.U u y.val,F.U u (generator F y)) ∈ (testGraph B).topologicalClosure := by
      rw [a]
      exact (generator F).mem_graph_iff.mpr ⟨⟨_,invariant F y u⟩,rfl,commute F y u⟩
    apply (h.dual_derivative b (domain_dense a) (schrodinger F y u)
      (h.closed b (domain_dense a) g u)).congr_deriv
    rw [inner_smul_right,neg_mul,neg_add_cancel]
  exact is_const_of_deriv_eq_zero (fun u => (r u).differentiableAt)
    (fun u => (r u).deriv) t s

theorem Equation.backward (h : Equation (fun _ => B) ψ) (b : Bounded ψ)
    (s t : ℝ) : F.U (-t) (ψ t) = F.U (-s) (ψ s) := by
  apply (Stone.dense F).eq_of_inner_left ℂ
  intro y g
  rw [← Stone.move F,← Stone.move F]
  exact Equation.conserved a h b ⟨y,g⟩ s t

omit [CompleteSpace H] in
theorem group_solution (x : H) : Equation (fun _ => B) (fun t => F.U t x) := by
  intro y t
  have g := (testGraph B).le_topologicalClosure (marked B y)
  rw [a] at g
  obtain ⟨z,e,v⟩ := (generator F).mem_graph_iff.mp g
  change z.val = y.val at e
  change generator F z = -I • B y at v
  have d : HasDerivAt (fun u => F.U (-u) y.val) (F.U (-t) (B y)) t := by
    have m := (schrodinger F z (-t)).scomp t (hasDerivAt_id' t).neg
    simpa only [Function.comp_def,e,v,map_neg,map_smul,smul_smul,neg_mul,I_mul_I,
      neg_one_smul,neg_neg,neg_smul,smul_neg,one_smul] using m
  have j (s : ℝ) (w : H) : ⟪F.U s x,w⟫_ℂ = ⟪x,F.U (-s) w⟫_ℂ := by
    rw [Stone.move,neg_neg]
  simp only [j]
  simpa only [inner_zero_left,add_zero] using (hasDerivAt_const t x).inner ℂ d

theorem group_complete : CompleteLaw (fun _ => B) := by
  refine ⟨domain_dense a,?_,?_⟩
  · intro s ψ φ h g b c e
    funext t
    apply (F.U (-t)).injective
    rw [Equation.backward a h b s t,Equation.backward a g c s t,e]
  intro s x
  exact ⟨fun t => F.U t (F.U (-s) x),by dsimp only; rw [← F.add,add_neg_cancel,F.zero],
    group_solution a _,fun t => by simp⟩

omit a in
theorem autonomous_iff :
    CompleteLaw (fun _ => B) ↔
      ∃ G : Flow H, (testGraph B).topologicalClosure = (generator G).graph :=
  ⟨fun p => ⟨p.group,p.core⟩,fun ⟨_,u⟩ => group_complete u⟩

end
end Theory.Galerkin
