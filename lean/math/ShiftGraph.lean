import math.OccupationShift
import math.GraphDictionary
import math.FockSlices

/-!
# Closed weighted shifts and a basis test for graph inclusion

Amplitudes in the output occupation basis determine the domain by
square summability. For either direction, finite combinations of
basis vectors approximate the input and the output together.
-/
namespace Theory.OccupationShift.Shift
noncomputable section
set_option autoImplicit false
open DiagonalEnergy DoubleCommutant BosonLevels
open RelativeGraph (vec)
open scoped InnerProductSpace
variable {ι : Type*} [DecidableEq ι] (S : Shift ι)

def graph (b : Bool) : Submodule ℂ (Pair (Space ι)) where
  carrier := {z | S.Acts b z.ofLp.1 z.ofLp.2}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    change x.ofLp.2 i + y.ofLp.2 i = ⟪S.out (!b) i,x.ofLp.1 + y.ofLp.1⟫_ℂ
    rw [hx,hy,inner_add_right]
  smul_mem' := by
    intro c x hx i
    change c * x.ofLp.2 i = ⟪S.out (!b) i,c • x.ofLp.1⟫_ℂ
    rw [hx,inner_smul_right]

theorem graph_iff (b : Bool) (x y : Space ι) :
    vec x y ∈ S.graph b ↔ S.Acts b x y := Iff.rfl

theorem closed (b : Bool) : IsClosed (S.graph b : Set (Pair (Space ι))) := by
  have h : (S.graph b : Set (Pair (Space ι))) =
      ⋂ i, {z | ⟪basis i,z.ofLp.2⟫_ℂ = ⟪S.out (!b) i,z.ofLp.1⟫_ℂ} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq,read_basis]
    rfl
  rw [h]
  exact isClosed_iInter fun _ => isClosed_eq
    (continuous_const.inner (continuous_snd.comp flat.continuous))
    (continuous_const.inner (continuous_fst.comp flat.continuous))

instance projection (b : Bool) : (S.graph b).HasOrthogonalProjection := by
  have : CompleteSpace (S.graph b) := (S.closed b).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem domain (b : Bool) (x : Space ι) :
    (∃ y, S.Acts b x y) ↔ Summable (fun i => ‖⟪S.out (!b) i,x⟫_ℂ‖^2) := by
  constructor
  · rintro ⟨y,hy⟩
    simp_rw [← show ∀ i, y i = ⟪S.out (!b) i,x⟫_ℂ from hy]
    exact (FockSlices.square _).mp (lp.memℓp y)
  · intro h
    exact ⟨⟨_,(FockSlices.square _).mpr h⟩,fun _ => rfl⟩

variable {S} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : Space ι} {b : Bool}

theorem Acts.into (e : S.Acts b x y) (U : Space ι ≃ₗᵢ[ℂ] H)
    (P : Submodule ℂ (Pair H)) (closedP : IsClosed (P : Set (Pair H)))
    (core : ∀ i, vec (U (basis i)) (U (S.out b i)) ∈ P) : vec (U x) (U y) ∈ P := by
  let A := U.toLinearIsometry.toContinuousLinearMap
  have h := ((expansion x).mapL A).prodMk (e.sum.mapL A)
  have hs := h.mapL flat.symm.toContinuousLinearMap
  apply closedP.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  apply P.sum_mem
  intro i _
  change vec (U (x i • basis i)) (U (x i • S.out b i)) ∈ P
  rw [map_smul,map_smul]
  exact P.smul_mem _ (core i)

end
end Theory.OccupationShift.Shift
