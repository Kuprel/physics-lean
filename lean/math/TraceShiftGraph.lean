import math.PairLabels
import math.TracePairCore

/-!
# The closed trace-square fields as number-dependent shifts

These equivalences use the original closed field graphs, including
both directions of domain membership. No boundedness assumption on
the trace operators or their occupation rates is needed.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis BosonLevels FieldGraph
open RelativeGraph (vec)
open scoped InnerProductSpace
variable {n : ℕ} [NeZero n] (h : 2 ≤ n)

theorem step_output (b : Bool) (a : Counts n) :
    matrixVector n (act h b (representative h a)) = fromTower n ((weights h).out b a) := by
  cases b with
  | true =>
    change matrixVector n (multiply n (representative h a)) = _
    rw [multiply_rep,map_smul,rep_basis,OccupationShift.Shift.raise,map_smul]
    rfl
  | false =>
    change matrixVector n (lowerPair h (representative h a)) = _
    by_cases e : a ∈ Set.range (next h)
    · obtain ⟨i,rfl⟩ := e
      rw [lower_next,map_smul,rep_basis]
      change _ = fromTower n ((weights h).out false ((weights h).push i))
      rw [OccupationShift.Shift.lower,map_smul]
      rfl
    rw [lower_missing h a e,map_zero,OccupationShift.Shift.ground _ e,map_zero]

theorem basis_graph (b : Bool) (a : Counts n) :
    vec (fromTower n (basis a)) (fromTower n ((weights h).out b a)) ∈
      graph matrixState (letter h b) := by
  rw [← step_output,← rep_basis h]
  exact in_graph h b _

theorem closed_correspondence (b : Bool) (x y : TowerSpace n) :
    (weights h).Acts b x y ↔
      vec (fromTower n x) (fromTower n y) ∈ graph matrixState (letter h b) := by
  constructor
  · intro e
    exact e.into (fromTower n) _ (inputs _ _).isClosed_topologicalClosure (basis_graph h b)
  · intro e i
    have hg := graph_test h b e (representative h i)
    rwa [rep_basis,step_output,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,
      read_basis] at hg

theorem full_graph (b : Bool) (x y : TowerSpace n) :
    (weights h).Acts b x y ↔
      (fromTower n x,fromTower n y) ∈ (field matrixState (letter h b)).graph := by
  rw [(matrix_core n).field_graph,closed_correspondence]

theorem field_domain (b : Bool) (x : TowerSpace n) :
    fromTower n x ∈ (field matrixState (letter h b)).domain ↔
      Summable (fun i => ‖⟪(weights h).out (!b) i,x⟫_ℂ‖^2) := by
  rw [← OccupationShift.Shift.domain]
  constructor
  · intro hx
    let y := field matrixState (letter h b) ⟨fromTower n x,hx⟩
    refine ⟨(fromTower n).symm y,(full_graph h b _ _).mpr ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (field matrixState (letter h b)).mem_graph ⟨_,hx⟩
  · rintro ⟨y,e⟩
    exact LinearPMap.mem_domain_of_mem_graph ((full_graph h b x y).mp e)

theorem raising (x y : TowerSpace n) :
    (fromTower n x,fromTower n y) ∈ (field matrixState (up h)).graph ↔
      (∀ a, y (next h a) = rate h a * x a) ∧ (∀ a ∉ Set.range (next h), y a = 0) :=
  (full_graph h true x y).symm.trans OccupationShift.Shift.raises

theorem lowering (x y : TowerSpace n) :
    (fromTower n x,fromTower n y) ∈ (field matrixState (down h)).graph ↔
      ∀ a, y a = rate h a * x (next h a) :=
  (full_graph h false x y).symm.trans OccupationShift.Shift.lowers

end
end Theory.MatrixOscillator.PairMode
