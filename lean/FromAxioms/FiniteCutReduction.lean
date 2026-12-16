import FromAxioms.FiniteEntropyRecovery

/-!
# Reduction of the midpoint argument to prepared vectors

Only the relative entropy at the earliest cut must be finite. For
each bounded preparation the regular states used to prove the midpoint
bound may have their own approximation errors and energy bounds.
-/

namespace FromAxioms.CutEntropy
open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Approximable.limit {D : ℝ → ℝ} {R : ℕ → ℝ → ℝ} {h : ℝ}
    (a : Tendsto (fun n => R n (-h)) atTop (𝓝 (D (-h))))
    (b : Tendsto (fun n => R n 0) atTop (𝓝 (D 0)))
    (c : Tendsto (fun n => R n h) atTop (𝓝 (D h)))
    (reg : ∀ n, Approximable H (R n) h) : Approximable H D h := by
  intro ε hp
  have hε : 0 < ε/2 := half_pos hp
  have u := a.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have m := b.eventually (lt_mem_nhds (sub_lt_self _ hε))
  have d := (a.sub c).eventually (lt_mem_nhds (sub_lt_self _ hε))
  obtain ⟨n,hu,hm,hd⟩ := (u.and (m.and d)).exists
  obtain ⟨A,z,Q,L,p,h1,h2,h3⟩ := reg n _ hε
  exact ⟨A,z,Q,L,p,by linarith,by linarith,by linarith⟩

end FromAxioms.CutEntropy

namespace FromAxioms.RelativeGraph
open DoubleCommutant CutEntropy Set Submodule Filter Topology Real MeasureTheory
open scoped InnerProductSpace ClosedSubmodule
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x y : H} {M : Algebra H} {r : Param}
variable {A : ℝ → VonNeumannAlgebra H} (inc : Monotone (fun t => (A t).toStarSubalgebra))
    (a : H) (ha : ‖a‖ = 1) (cyc : ∀ t, Cyclic (A t).toStarSubalgebra a)

theorem finite_reduction (x : States H) {h : ℝ} (hh : 0 ≤ h)
    (i : Integrable ((family inc a ha cyc).deficit x (-h)) spectralMeasure)
    (reg : ∀ y : States H, (∃ T : (A (-h)).toStarSubalgebra, y.val = T.val a) →
      Approximable H ((family inc a ha cyc).entropy spectralMeasure y) h) :
    Approximable H ((family inc a ha cyc).entropy spectralMeasure x) h := by
  obtain ⟨y,_,rep,lim⟩ := finite_recovery inc a ha cyc x _ i
  exact Approximable.limit
    (R:=fun n => (family inc a ha cyc).entropy spectralMeasure (y n))
    (lim _ le_rfl).2.2 (lim 0 (neg_nonpos.mpr hh)).2.2 (lim h (neg_le_self hh)).2.2
    (fun n => reg _ (rep n))
end
end FromAxioms.RelativeGraph
