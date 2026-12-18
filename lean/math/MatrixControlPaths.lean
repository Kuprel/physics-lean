import math.QuantumOperations
import math.BitTestLimits

/-!
# Continuous reversibility on the matrix state space

The operator image consists of all unitary conjugations. The construction is independent of which
binary tests the laboratory can carry out.
-/
namespace Theory.MatrixControlPaths
noncomputable section
open Set Matrix QuantumOperations KadisonWigner StateAutomorphisms
open scoped ComplexOrder Matrix.Norms.L2Operator

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix.unitaryGroup (Fin n) ℂ

def controls : G →* (M →L[ℝ] M) where
  toFun u := (conjN u.val).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun x => conjN_one x
  map_mul' u v := ContinuousLinearMap.ext fun x => conjN_mul u.val v.val x

theorem continuous : Continuous (controls n) := by
  apply continuous_clm_apply.mpr
  intro x
  change Continuous (fun u : G => u.val * x * u.valᴴ)
  exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.matrix_conjTranspose

/-- The action seen on matrices is exactly the available change on
the weighted span, including its action on all normalized states. -/
theorem actual (g : Module.End ℝ (Space n)) :
    g ∈ (family n).changes ↔ ∃ u : G, ∀ x, (g x).val = controls n u x.val := by
  constructor
  · rintro ⟨U,hU,rfl⟩
    exact ⟨⟨U,Matrix.mem_unitaryGroup_iff'.mpr hU⟩,fun _ => rfl⟩
  · rintro ⟨u,h⟩
    exact ⟨u.val,Matrix.mem_unitaryGroup_iff'.mp u.property,LinearMap.ext fun x => Subtype.ext (h x)⟩

theorem compact_image (hn : 1 ≤ n) : IsCompact (range (controls n)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hc : IsCompact (unitary M : Set M) := by
    apply (isCompact_closedBall (0 : M) 1).of_isClosed_subset isClosed_unitary
    intro A h
    rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary h]
  let : CompactSpace G := isCompact_iff_compactSpace.mp hc
  exact isCompact_range (continuous n)

/-- An operator path between any two pure states in the full matrix model. -/
theorem joined_on_extreme {x y : M}
    (hx : x ∈ (densities (Fin n)).extremePoints ℝ)
    (hy : y ∈ (densities (Fin n)).extremePoints ℝ) :
    ∃ g : range (controls n), Joined (⟨1,⟨1,map_one (controls n)⟩⟩ : range (controls n)) g ∧
      g.val x = y := by
  rw [extremePoints_densities] at hx hy
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨U,cu,start,_,unit,move⟩ := Universal.continuous_reversible_path u v hu hv
  let f (t : ℝ) : G := ⟨U t,unit t⟩
  let p (t : ℝ) : range (controls n) := ⟨controls n (f t),mem_range_self _⟩
  have cont : Continuous p := ((continuous n).comp (cu.subtype_mk unit)).subtype_mk _
  have initial : p 0 = ⟨1,1,map_one (controls n)⟩ :=
    Subtype.ext ((congrArg (controls n) (show f 0 = 1 from Subtype.ext start)).trans (map_one _))
  refine ⟨p 1,?_,?_⟩
  · rw [← initial]
    exact ⟨⟨⟨fun t => p t,cont.comp continuous_subtype_val⟩,rfl,rfl⟩⟩
  · change conjN (U 1) (Universal.ketbra u u) = Universal.ketbra v v
    rw [conjN_ketbra,move]

end
end Theory.MatrixControlPaths
