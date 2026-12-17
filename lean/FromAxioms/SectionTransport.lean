import FromAxioms.SectionDecay

/-!
# Differentiating a translated family of spatial profiles

Only the test functions are differentiated. This calculation applies
to an arbitrary continuous multilinear operator at a fixed time.
-/
namespace FromAxioms.SectionTransport
open SectionDecay Function
open SliceMaps (Spatial restrict)
open SliceSmooth (time)
open Finset
noncomputable section
variable {k : ℕ}

def P (i : Fin k) (F : Tests k) : Tests k := update F i (time (F i))

theorem continuous_P (i : Fin k) : Continuous (P i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simpa only [P, update_self,Function.comp_def] using (time.continuous.comp (continuous_apply i) :
      Continuous (fun F : Tests k => time (F i)))
  simpa only [P, update_of_ne h] using (continuous_apply j : Continuous (fun F : Tests k => F j))

theorem update_q (t : Times k) (F : Tests k) (i : Fin k) :
    q t (P i F) = update (q t F) i (restrict (t i) (time (F i))) := by
  ext j : 1
  by_cases h : j = i
  · subst j; simp [P,q]
  simp [P,q,h]

private theorem paths {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : Fin k → ℝ → X) (h : ∀ i s, HasDerivAt (f i) (g i s) s)
    (t v : Times k) (u : ℝ) :
    HasDerivAt (fun b : ℝ => fun i => f i ((t-b • v) i))
      (fun i => (-v i) • g i ((t-u • v) i)) u := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have a : HasDerivAt (fun b : ℝ => (t-b • v) i) (-v i) u := by
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
      (((hasDerivAt_id' u).mul_const (v i)).const_sub (t i))
  exact (h i ((t-u • v) i)).scomp u a

theorem profiles (t v : Times k) (F : Tests k) (u : ℝ) :
    HasDerivAt (fun b : ℝ => q (t-b • v) F)
      (fun i => (-v i) • restrict ((t-u • v) i) (time (F i))) u :=
  paths (X := Spatial) (fun i s => restrict s (F i)) (fun i s => restrict s (time (F i)))
    (fun i => SliceSmooth.smooth (F i)) t v u

abbrev Operator (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Spatial) E

private theorem along {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) E)
    (f : ℝ → Fin k → X) (g : Fin k → X) (u : ℝ) (h : HasDerivAt f g u) :
    HasDerivAt (fun b => M (f b)) (∑ i, M (update (f u) i (g i))) u := by
  have a := (M.hasFDerivAt (f u)).comp_hasDerivAt u h
  rw [ContinuousMultilinearMap.linearDeriv_apply] at a
  exact a

theorem derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Operator k E) (t v : Times k) (F : Tests k) (u : ℝ) :
    HasDerivAt (fun b : ℝ => M (q (t-b • v) F))
      (∑ i, (-v i) • M (q (t-u • v) (P i F))) u := by
  have a := along (X := Spatial) M (fun b : ℝ => q (t-b • v) F)
    (fun i => (-v i) • restrict ((t-u • v) i) (time (F i))) u (profiles t v F u)
  simp only [ContinuousMultilinearMap.map_update_smul,← update_q] at a
  exact a

end
end FromAxioms.SectionTransport
