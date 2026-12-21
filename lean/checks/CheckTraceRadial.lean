import checks.CheckTraceRotations

/-!
# Radial dependence in the selected vacuum

Move the difference of the two arguments to the time axis. Its norm
then determines the full real two-point reading of the centered trace.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open WilsonAxes

def exchange (x : Points 2) : Points 2 := WithLp.toLp 2 (x.ofLp ∘ Equiv.swap 0 1)

theorem flip (h : T.Reconstructed) (u v : T.Field 4) {x : Points 2}
    (p : x ∈ WilsonFamily.separated 2) :
    two (T := T) u v x = two (T := T) v u (exchange x) := by
  have e := h.permutation (some T.selected) (n := 2) ![⟨4,u⟩,⟨4,v⟩] x p (Equiv.swap 0 1)
  have q : (![⟨4,u⟩,⟨4,v⟩] : Fin 2 → T.Tag) ∘ Equiv.swap 0 1 = ![⟨4,v⟩,⟨4,u⟩] := by
    funext i
    fin_cases i <;> simp
  rw [q] at e
  exact e.symm

theorem expand (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    {x : Points 2} (p : x ∈ WilsonFamily.separated 2) :
    correlation T x = (two (T := T) T.stressTrace T.stressTrace x -
      vacuumValue T * onePoint (T := T) T.stressTrace (x 0) -
      vacuumValue T * (onePoint (T := T) T.stressTrace (x 1) - vacuumValue T)).re := by
  have e : pairTags T = ![⟨4,T.centeredTrace⟩,⟨4,T.centeredTrace⟩] := by
    funext i
    fin_cases i <;> rfl
  have q : exchange x ∈ WilsonFamily.separated 2 := by
    intro i j f
    exact (Equiv.swap (0:Fin 2) 1).injective (p f)
  have u : exchange x 1 = x 0 := by simp [exchange]
  rw [correlation,e]
  change (two (T := T) T.centeredTrace T.centeredTrace x).re = _
  rw [centered_two b p,flip h _ _ p,centered_two b q,u,← flip h _ _ p,centered_one b a]

theorem rotated_one (W : T.StressWardLaws) (R : Ward.Rotation) (z : Spacetime) :
    onePoint (T := T) T.stressTrace (rot R z) = onePoint (T := T) T.stressTrace z := by
  have c := W.covariance (some T.selected) 1 (fun _ => ⟨4,T.stressTrace⟩)
    (WithLp.toLp 2 fun _ => z) (fun i j _ => Subsingleton.elim i j) R
  simp only [invariant W R] at c
  exact c

theorem rotated_two (W : T.StressWardLaws) (R : Ward.Rotation) {x : Points 2}
    (p : x ∈ WilsonFamily.separated 2) :
    two (T := T) T.stressTrace T.stressTrace (Ward.rotated R x) =
      two (T := T) T.stressTrace T.stressTrace x := by
  have c := W.covariance (some T.selected) 2 (fun _ => ⟨4,T.stressTrace⟩) x p R
  have e : (![⟨4,T.stressTrace⟩,⟨4,T.stressTrace⟩] : Fin 2 → T.Tag) =
      fun _ => ⟨4,T.stressTrace⟩ := by
    funext i
    fin_cases i <;> rfl
  simp only [invariant W R] at c
  rw [two,two,e]
  exact c

theorem rotated (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T) (W : T.StressWardLaws)
    (R : Ward.Rotation) {x : Points 2} (p : x ∈ WilsonFamily.separated 2) :
    correlation T (Ward.rotated R x) = correlation T x := by
  have q : Ward.rotated R x ∈ WilsonFamily.separated 2 := by
    intro i j e
    apply p
    have k := rot_dist R (x i) (x j)
    rw [show rot R (x i) = rot R (x j) from e,sub_self,norm_zero] at k
    exact sub_eq_zero.mp (norm_eq_zero.mp k.symm)
  rw [expand h b a q,expand h b a p,rotated_two W R p]
  have k (i) : Ward.rotated R x i = rot R (x i) := rfl
  rw [k,k,rotated_one W,rotated_one W]

theorem radial (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) (P : Phases T) {x : Points 2} (p : x ∈ WilsonFamily.separated 2) :
    correlation T x = (T.traceTwo ‖x 1 - x 0‖).re := by
  let z := x 1 - x 0
  have q : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => absurd (p e) (by decide))
  obtain ⟨R,u,_⟩ := turn timeAxis (v := ‖z‖⁻¹ • z) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr q.le),inv_mul_cancel₀ q.ne'])
  have e : Ward.rotated R x 1 - Ward.rotated R x 0 = EuclideanSpace.single timeAxis ‖z‖ := by
    change rot R (x 1) - rot R (x 0) = _
    rw [← map_sub,← axis_multiple,← u,← map_smul,smul_inv_smul₀ q.ne']
  rw [← rotated h b a W R p,at_origin h P q]
  apply on_axis h P q
  · have j := congrArg (fun v : Spacetime => v timeAxis) e
    simpa [time] using j
  apply WithLp.ofLp_injective 2
  funext i
  have j := congrArg (fun v : Spacetime => v i.castSucc) e
  have ne : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
  simpa [spatial,timeAxis,sub_eq_zero,ne] using j

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.exchange
#print axioms WilsonPublicCheck.Trace.flip
#print axioms WilsonPublicCheck.Trace.expand
#print axioms WilsonPublicCheck.Trace.rotated_one
#print axioms WilsonPublicCheck.Trace.rotated_two
#print axioms WilsonPublicCheck.Trace.rotated
#print axioms WilsonPublicCheck.Trace.radial
