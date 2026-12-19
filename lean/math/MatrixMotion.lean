import math.MatrixControlPaths
import math.MatrixLabs
import math.ClosedChanges
import math.PureReachability

set_option autoImplicit false

/-!
# Unitary motion in measured coordinates

A linear chart need only be faithful on the normalized states. If its
image spans the displayed space, agreement on states fixes a unique
operator there. Thus a path of unitary conjugations induces a continuous
path of displayed operators, even when there is no continuous choice of
control labels.
-/
namespace Theory.MatrixMotion
noncomputable section
open Set Matrix QuantumOperations MatrixControlPaths StateAutomorphisms
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem liftable (u : range (controls n)) :
    ∃ f ∈ (family n).changes, ∀ x, (f x).val = u.val x.val := by
  obtain ⟨_,g,rfl⟩ := u
  exact ⟨turn g.val, ⟨g.val,mem_unitaryGroup_iff'.mp g.property,rfl⟩,fun _ => rfl⟩

private def lift (u : range (controls n)) := (liftable u).choose

private theorem apply_lift (u : range (controls n)) (x : Space n) :
    (lift u x).val = u.val x.val := (liftable u).choose_spec.2 x

omit [FiniteDimensional ℝ V] in
private theorem continuous_lift (C : Space n →ₗ[ℝ] V) (x : Space n) :
    Continuous fun u : range (controls n) => C (lift u x) := by
  let S : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    Submodule.span ℝ (QuantumCone.quantumSystem n).states
  let R : S →ₗ[ℝ] V := C
  have h : Continuous fun u : range (controls n) =>
      ((lift u x).val : Matrix (Fin n) (Fin n) ℂ) := by
    simp_rw [apply_lift]
    exact continuous_subtype_val.clm_apply continuous_const
  exact R.continuous_of_finiteDimensional.comp (h.subtype_mk (fun u => (lift u x).property))

theorem closed (hn : 1 ≤ n) (c : Space n ≃ₗ[ℝ] V) :
    IsClosed (CompactDevices.chartAction c '' ((family n).changes : Set (Module.End ℝ (Space n)))) := by
  let f (u : range (controls n)) := CompactDevices.chartAction c (lift u)
  have cont : Continuous f := by
    apply continuous_clm_apply.mpr
    intro x
    exact continuous_lift c.toLinearMap (c.symm x)
  have eq : range f = CompactDevices.chartAction c '' ((family n).changes : Set (Module.End ℝ (Space n))) := by
    ext g
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨lift u,(liftable u).choose_spec.1,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨u,hu⟩ := (actual n a).mp ha
      let v : range (controls n) := ⟨_,mem_range_self u⟩
      have h : lift v = a := LinearMap.ext fun x =>
        Subtype.ext ((apply_lift v x).trans (hu x).symm)
      exact ⟨v,congrArg (CompactDevices.chartAction c) h⟩
  let := isCompact_iff_compactSpace.mp (compact_image n hn)
  rw [← eq]
  exact (isCompact_range cont).isClosed

private theorem pure_matrix {x : Space n} (hx : x ∈ ((family n).states).extremePoints ℝ) :
    x.val ∈ (densities (Fin n)).extremePoints ℝ := by
  let C := chart (Equiv.refl (Fin n))
  have cv : Convex ℝ (family n).states := by
    rw [← MatrixLabs.normalized]
    exact Apart.base_convex _
  have h : C x ∈ (⇑C '' (family n).states).extremePoints ℝ :=
    (PureReachability.pure_iff C.toAffineMap cv (chart_inj _).injOn hx.1).mp hx
  rw [show ⇑C '' (family n).states = densities (Fin n) from chart_states _] at h
  exact h

theorem transport {G : Type*} [Group G] (ρ : G →* (V →L[ℝ] V)) (C : Space n →ₗ[ℝ] V)
    {S : Set V} (image : ⇑C '' (family n).states = S) (faith : InjOn C (family n).states)
    (inside : (interior S).Nonempty)
    (encode : ∀ f ∈ (family n).changes, ∃ g, ∀ x ∈ (family n).states, ρ g (C x) = C (f x))
    (x : V) (hx : x ∈ S.extremePoints ℝ) (y : V) (hy : y ∈ S.extremePoints ℝ) :
    ∃ g : range ρ, Joined (⟨1,1,map_one ρ⟩ : range ρ) g ∧ g.val x = y := by
  have sp : Submodule.span ℝ S = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _ (inside.mono (interior_mono Submodule.subset_span))
  have reps (u : range (controls n)) :
      ∃ g : range ρ, ∀ z ∈ (family n).states, g.val (C z) = C (lift u z) := by
    obtain ⟨g,h⟩ := encode (lift u) (liftable u).choose_spec.1
    exact ⟨⟨_,mem_range_self g⟩,h⟩
  choose act rep using reps
  rw [← image] at sp hx hy
  have cont : Continuous act := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply continuous_clm_apply.mpr
    intro z
    have hz := Submodule.eq_top_iff'.mp sp z
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a,ha,rfl⟩ := hw
      simpa only [Function.comp_def,rep _ _ ha] using continuous_lift C a
    | zero => simp only [map_zero]; exact continuous_const
    | add _ _ _ _ u v => simp only [map_add]; exact u.add v
    | smul a _ _ u => simp only [map_smul]; exact u.const_smul a
  let idOp : range (controls n) := ⟨1,1,map_one _⟩
  have start : act idOp = ⟨1,1,map_one ρ⟩ := by
    apply Subtype.ext
    suffices (act idOp).val.toLinearMap = LinearMap.id by
      exact ContinuousLinearMap.ext fun z => DFunLike.congr_fun this z
    apply LinearMap.ext_on sp
    rintro _ ⟨a,ha,rfl⟩
    exact (rep _ a ha).trans (congrArg C (Subtype.ext (apply_lift idOp a)))
  obtain ⟨a,ha,rfl⟩ := hx.1
  obtain ⟨b,hb,rfl⟩ := hy.1
  have cv : Convex ℝ (family n).states := by
    rw [← MatrixLabs.normalized]
    exact Apart.base_convex _
  obtain ⟨u,path,move⟩ := joined_on_extreme n
    (pure_matrix ((PureReachability.pure_iff C.toAffineMap cv faith ha).mpr hx))
    (pure_matrix ((PureReachability.pure_iff C.toAffineMap cv faith hb).mpr hy))
  exact ⟨act u,start ▸ (path.map cont),
    (rep u a ha).trans (congrArg C (Subtype.ext ((apply_lift u a).trans move)))⟩

end
end Theory.MatrixMotion
