import math.ParticleConfigurations

/-!
# Loops and geometric braids

A geometric braid consists of labelled strands without collisions,
ending at a permutation of their starting positions. Work modulo
homotopy through such strands with fixed endpoints. Stacking first
performs the right factor, then relabels the left factor to match.
-/

namespace Theory.GeometricBraids

open ParticleConfigurations Equiv Path.Homotopic
noncomputable section

variable {n : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]

/-- A homotopy class of motions of the labelled points. In the plane
the graphs of the coordinate paths are the strands of a geometric braid. -/
structure Motion (x : Ordered n E) where
  perm : Perm (Fin n)
  paths : Path.Homotopic.Quotient x (perm • x)

variable {x : Ordered n E}

def project (a : Motion x) : FundamentalGroup (Unordered n E) (forget x) :=
  .fromPath ((a.paths.map ⟨forget, covering.continuous⟩).cast rfl (covering.map_smul a.perm).symm)

theorem endpoint (a : Motion x) :
    (covering.isCoveringMap.monodromy (project a).toPath
      (⟨x, rfl⟩ : (forget : Ordered n E → Unordered n E) ⁻¹' {forget x})).val = a.perm • x := by
  let y : (forget : Ordered n E → Unordered n E) ⁻¹' {forget x} :=
    ⟨a.perm • x, covering.map_smul a.perm⟩
  have e := covering.isCoveringMap.monodromy_eq_of_map_eq
    (γ := (project a).toPath) (ex := ⟨x, rfl⟩) (ey := y) a.paths (by
      unfold project
      erw [Quotient.cast_cast, Quotient.cast_rfl_rfl])
  exact congrArg Subtype.val e

theorem project_injective : Function.Injective (project (x := x)) := by
  rintro ⟨σ, p⟩ ⟨τ, q⟩ h
  have eq := endpoint (x := x) ⟨σ, p⟩
  rw [h, endpoint] at eq
  have ht : τ = σ := covering.isCancelSMul.right_cancel _ _ x eq
  subst τ
  congr 1
  apply covering.isCoveringMap.injective_path_homotopic_map x (σ • x)
  have he := congrArg (fun z : FundamentalGroup (Unordered n E) (forget x) =>
    Path.Homotopic.Quotient.cast z.toPath rfl (covering.map_smul σ (e := x))) h
  simpa only [project, FundamentalGroup.toPath, FundamentalGroup.toArrow, FundamentalGroup.fromPath,
    FundamentalGroup.fromArrow, Quotient.cast_cast, Quotient.cast_rfl_rfl] using he

theorem project_surjective : Function.Surjective (project (x := x)) := by
  rintro ⟨γ⟩
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨Γ, hΓ, h0⟩ := covering.isCoveringMap.exists_path_lifts
      γ.toContinuousMap x γ.source
    have h1 : forget (Γ 1) = forget x := (congrFun hΓ 1).trans γ.target
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp (covering.apply_eq_iff_mem_orbit.mp h1)
    let p : Path x (σ • x) := { toContinuousMap := Γ, source' := h0, target' := hσ.symm }
    refine ⟨⟨σ, Path.Homotopic.Quotient.mk p⟩, ?_⟩
    unfold project
    simp only [← Quotient.mk_map, ← Quotient.mk_cast]
    exact congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) (Path.ext hΓ)

/-- Use the convention for multiplication in Lean's fundamental group.
The second motion b runs first. -/
def stack (a b : Motion x) : Motion x where
  perm := b.perm * a.perm
  paths := (b.paths.trans
    (a.paths.map ⟨fun y => b.perm • y, continuous_const_smul _⟩)).cast rfl
      (mul_smul b.perm a.perm x)

theorem project_stack (a b : Motion x) : project (stack a b) = project a * project b := by
  obtain ⟨σ, a⟩ := a
  obtain ⟨τ, b⟩ := b
  induction a using Path.Homotopic.Quotient.ind with
  | mk a =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk b =>
      rw [FundamentalGroup.mul_def]
      refine congrArg FundamentalGroup.fromPath ?_
      simp only [project, stack, ← Quotient.mk_map, ← Quotient.mk_trans, ← Quotient.mk_cast]
      apply congrArg Path.Homotopic.Quotient.mk
      apply Path.ext
      funext t
      change forget ((b.trans (a.map (continuous_const_smul τ))) t) = _
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split
      · rfl
      · exact covering.map_smul τ

private def projection (x : Ordered n E) : Motion x ≃ FundamentalGroup (Unordered n E) (forget x) :=
  Equiv.ofBijective project ⟨project_injective, project_surjective⟩

instance : Group (Motion x) := (projection x).group

/-- The group structure transported through the covering is ordinary
stacking on representatives. -/
theorem mul_eq_stack (a b : Motion x) : a * b = stack a b := by
  apply project_injective
  exact ((projection x).mulEquiv.map_mul a b).trans (project_stack a b).symm

/-- The fundamental group of an unordered planar configuration is
the geometric braid group. This uses paths with fixed endpoints in the
labelled space and the explicit stacking law above. -/
def planar_braids (x : Ordered n (EuclideanSpace ℝ (Fin 2))) :
    FundamentalGroup (Unordered n (EuclideanSpace ℝ (Fin 2))) (forget x) ≃* Motion x :=
  (projection x).mulEquiv.symm

end
end Theory.GeometricBraids
