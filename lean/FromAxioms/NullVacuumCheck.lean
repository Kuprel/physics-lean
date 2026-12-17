import FromAxioms.NullLinearDomain
import FromAxioms.NullOppositeState

/-!
# Equality in the vacuum and for excitations to the left

The modular spectral integral is finite and vanishes, by an explicit
trial operator in the graph. The regulated characteristic is one even
when one insertion is moved by the modular group. This verifies the
domain conditions and exact saturation at arbitrary area and time.
A distinct coherent state gives the same right measurements on all
cuts later than a single fixed earlier cut.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open CutEntropy

private theorem density_le_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : RelativeGraph.Algebra H) {a : H} (ha : ‖a‖ = 1) (r : Param) :
    RelativeGraph.density M a a r ≤ 0 := by
  let c := (r:ℝ)/(1+(r:ℝ))
  let T : M := ⟨(c:ℂ) • (1 : H →L[ℂ] H),
    M.toSubalgebra.toSubmodule.smul_mem _ M.one_mem⟩
  have hr : 0 < (r:ℝ) := r.property
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ 1 - c := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have e : RelativeGraph.loss T.val a a r = 1/(1+(r:ℝ)) := by
    simp only [RelativeGraph.loss,T,star_smul,star_one,star_trivial,
      smul_apply,one_apply_eq_self,Complex.coe_smul]
    rw [← show ((1:ℝ)-c) • a = a-c • a by rw [sub_smul,one_smul],norm_smul,norm_smul,
      Real.norm_of_nonneg hd,Real.norm_of_nonneg hc,ha]
    unfold c
    field_simp
    ring
  have h := RelativeGraph.minimal (a:=a) (x:=a) (r:=r) T
  rw [RelativeGraph.res_identity ha,e] at h
  exact nonpos_of_mul_nonpos_right (by linarith only [h]) hr

variable (C : Cut) (ℏ m : ℝ) (z : ℂ)

def ground : State C.space := ⟨C.coherent 0,C.coherent_norm 0⟩

theorem self_entropy (q : Split m C.space) (e : q.Ω = C.coherent 0) (t : ℝ) :
    Integrable (fun p => p) (q.law (ground C) t) ∧ q.entropy (ground C) t = 0 := by
  have d : RelativeGraph.density (q.left t).toStarSubalgebra q.Ω (ground C).val =
      fun _ => 0 := by
    funext r
    refine le_antisymm ?_
      ((NullPatch.graphs (vacuum m) (vacuum m) q.product).nonneg (ground C) t r)
    rw [e]
    exact density_le_zero _ (C.coherent_norm 0) r
  have i : RelativeGraph.FiniteAt (q.left t) q.Ω (ground C).val := by
    rw [RelativeGraph.FiniteAt,d]
    simp
  obtain ⟨a,b⟩ := q.logarithm (ground C) t
  refine ⟨a.mp i,?_⟩
  rw [← b i]
  change RelativeGraph.relative (q.left t) q.Ω (ground C).val = 0
  rw [RelativeGraph.relative,d,integral_zero]

theorem vacuum_generator (B : Region) (t u : ℝ) :
    generator (C.coherent 0) B ℏ m t u z = 0 := by
  have h (s w : ℝ) : mixed (C.coherent 0) ℏ z w u (modular C B m t s) = fun _ => 0 := by
    funext n
    rw [mixed,modular,transported _ ((B.moveBy C t).boostAt (-s)) (B.vacuum_boost C m t (-s)),
      vacuum_normal]
  have j : limUnder (atTop : Filter ℕ) (fun _ => (0:ℝ)) = 0 :=
    tendsto_const_nhds.limUnder_eq
  unfold generator orbit
  simp [h,j]

theorem ground_regular (h : 0 < ℏ) : RegularState (ground C) ℏ m :=
  ⟨h,.of_forall (vacuum_smooth C ℏ)⟩

theorem ground_local : Local (ground C) ℏ m z := by
  refine ⟨vacuum_smooth C ℏ z,?_,Eventually.of_forall fun A => ?_⟩
  · change ContinuousAt (fun y => stress (C.coherent 0) ℏ 0 y) z
    simp only [vacuum_stress]
    exact continuousAt_const
  refine ⟨⟨-1,by norm_num,(self_entropy C m ((Disk.region z A).split C m)
    (Subtype.ext ((Disk.region z A).split C m).vacuum_eq) (-1)).1⟩,?_,?_,⟨1,by norm_num,?_⟩,?_,?_⟩
  all_goals
    have e (u : ℝ) : stress (ground C).val ℏ u = fun _ => 0 := funext (vacuum_stress C ℏ u)
    have f : flux (ground C).val ℏ z A = fun _ => 0 := by funext u; simp [flux,e]
    simp [f,e,IntegrableOn,continuous_const]

theorem ground_entropy (A t : ℝ) : entropy (ground C) ℏ m z A t = 0 := by
  rw [entropy,(self_entropy C m ((Disk.region z A).split C m)
    (Subtype.ext ((Disk.region z A).split C m).vacuum_eq) t).2]
  simp [right,part,ground,vacuum_generator]

theorem ground_equality (A t : ℝ) :
    ℏ * (curvature (entropy (ground C) ℏ m z A) t / A) =
      2*π*stress (ground C).val ℏ 0 z := by
  simp only [curvature,ground_entropy]
  simp [ground,vacuum_stress]

theorem opposite_entropy {l t : ℝ} (hl : l ≤ 0) (ht : l ≤ t)
    {v : One} (hv : v ∈ base) (A : ℝ) :
    Integrable (fun r => r) (((Disk.region z A).split C m).law (opposite C l v) t) ∧
      entropy (opposite C l v) ℏ m z A t = 0 := by
  let q := (Disk.region z A).split C m
  have s : RelativeGraph.Same (q.left t).commutant (ground C).val (opposite C l v).val :=
    opposite_same C (Disk.region z A) m hl ht hv
  have i := (self_entropy C m q (Subtype.ext q.vacuum_eq) t).1
  exact ⟨(relative_restrict (B:=Disk.region z A) (v:=ground C) (w:=opposite C l v)
    s i).1,(entropy_restrict (v:=ground C) (w:=opposite C l v) (z:=z) (A:=A) s i ℏ).symm.trans
      (ground_entropy C ℏ m z A t)⟩

theorem opposite_stress {l : ℝ} (hl : l < 0) {v : One} (hv : v ∈ base) :
    stress (opposite C l v).val ℏ 0 z = 0 := by
  have k : z ∈ interior (Disk.disk z 1) :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (Disk.positive 1))
  have a := same_stress (opposite_same C (Disk.region z 1) 0 hl.le le_rfl hv)
    ℏ z (inside C z 1 k l) hl
  exact a.symm.trans (vacuum_stress C ℏ 0 z)

/-- One nonvacuum state works simultaneously at all centers and areas.
The relative entropy is finite throughout the indicated interval. -/
theorem nonvacuum_equality {l : ℝ} (hl : l < 0) :
    ∃ x : State C.space, ‖⟪(ground C).val,x.val⟫_ℂ‖ < 1 ∧
      ∀ (ℏ m : ℝ) (z : ℂ) (A : ℝ),
        (∀ t ≥ l, Integrable (fun r => r) (((Disk.region z A).split C m).law x t) ∧
          entropy x ℏ m z A t = 0) ∧
        stress x.val ℏ 0 z = 0 ∧
        ∀ h : ℝ, 0 < h → h ≤ -l →
          ℏ * (curvature (entropy x ℏ m z A) h / A) = 2*π*stress x.val ℏ 0 z := by
  obtain ⟨v,hv,nz⟩ := real_nonzero
  refine ⟨opposite C l v,opposite_overlap C l nz,fun ℏ m z A => ?_⟩
  have j (t : ℝ) (ht : l ≤ t) := opposite_entropy C ℏ m z hl.le ht hv A
  have e := opposite_stress C ℏ z hl hv
  refine ⟨j,e,fun h hh k => ?_⟩
  simp [curvature,(j (-h) (by linarith)).2,(j 0 hl.le).2,(j h (hl.trans hh).le).2,e]

end
end FromAxioms.NullStress
