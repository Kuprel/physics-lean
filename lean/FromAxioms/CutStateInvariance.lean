import FromAxioms.FiniteCutReduction
import FromAxioms.CyclicComplement

/-!
# Relative entropy depends only on the restricted state

At each spectral parameter the projection norm is the distance to
the complementary graph. Testing that distance against an operator Y
uses only ‖(1-Y)ψ‖ and a vacuum term. Thus a purification can be
changed at the earliest cut without affecting any later entropy.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant Submodule Set CutEntropy
open scoped InnerProductSpace ClosedSubmodule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a x y : H}

/-- Agreement on all squared norms is agreement on all positive tests. -/
def Same (M : VonNeumannAlgebra H) (x y : H) :=
  ∀ Y ∈ M, ‖Y x‖ = ‖Y y‖

theorem Same.mono {N : VonNeumannAlgebra H} (h : Same M x y) (k : N ≤ M) :
    Same N x y := fun T ht => h T (k ht)

theorem Same.symm (h : Same M x y) : Same M y x := fun T ht => (h T ht).symm

theorem dual_span {z : Pair H}
    (hz : z ∈ span ℝ (range (fun Y : opposite M.toStarSubalgebra =>
      dual M.toStarSubalgebra a Y x))) :
    ∃ Y : opposite M.toStarSubalgebra, z = dual M.toStarSubalgebra a Y x := by
  have mem (Y : H →L[ℂ] H) : Y ∈ opposite M.toStarSubalgebra ↔ Y ∈ M.commutant := by
    rw [opposite_eq]
    rfl
  induction hz using Submodule.span_induction with
  | mem _ h => exact h.elim fun Y he => ⟨Y,he.symm⟩
  | zero =>
    exact ⟨⟨0,(mem _).mpr (zero_mem _)⟩,by simp [dual,vec]; rfl⟩
  | add _ _ _ _ h k =>
    obtain ⟨B,rfl⟩ := h
    obtain ⟨C,rfl⟩ := k
    refine ⟨⟨B.val + C.val,(mem _).mpr
      (add_mem ((mem _).mp B.property) ((mem _).mp C.property))⟩,?_⟩
    apply WithLp.ofLp_injective
    simp [dual,vec,add_comm]
  | smul c _ _ ih =>
    obtain ⟨B,rfl⟩ := ih
    refine ⟨⟨(c:ℂ) • B.val,(mem _).mpr
      (M.commutant.toStarSubalgebra.toSubalgebra.toSubmodule.smul_mem _ ((mem _).mp B.property))⟩,?_⟩
    apply WithLp.ofLp_injective
    simp [dual,vec,star_smul]

theorem Same.projection_le (h : Same M.commutant x y)
    (cyc : Cyclic M.toStarSubalgebra a) (r : Param) :
    ‖(plane M.toStarSubalgebra a x r).starProjection (vec x 0)‖ ≤
    ‖(plane M.toStarSubalgebra a y r).starProjection (vec y 0)‖ := by
  let K := fun u => plane M.toStarSubalgebra a u r
  let b := Real.sqrt (r:ℝ) • a
  let v := fun u : H => vec u 0
  let c := ‖(K x).starProjection (v x)‖
  have e (u : H) : (K u)ᗮ = generated (dual M.toStarSubalgebra b) u := cores (cyc.scaled r)
  have bound (w : Pair H) (hw : w ∈ (K y)ᗮ) : c ≤ ‖v y - w‖ := by
    rw [e] at hw
    suffices (generated (dual M.toStarSubalgebra b) y : Set (Pair H)) ⊆
        {z | c ≤ ‖v y-z‖} from this hw
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
    intro z hz
    obtain ⟨Y,rfl⟩ := dual_span (M:=M) (a:=b) (x:=y) hz
    let w' := dual M.toStarSubalgebra b Y x
    have m : w' ∈ (K x)ᗮ := by rw [e]; exact generator Y
    have d : ‖v x - w'‖ = ‖v y - dual M.toStarSubalgebra b Y y‖ := by
      have my : Y.val ∈ M.commutant := (show Y.val ∈ (M.commutant : Set (H →L[ℂ] H)) by
        rw [← opposite_eq]
        exact Y.property)
      have eq := h (1-Y.val) (sub_mem (one_mem _) my)
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
      change ‖(1-Y.val) x‖^2 + ‖(0:H) - (-(star Y.val b))‖^2 =
        ‖(1-Y.val) y‖^2 + ‖(0:H) - (-(star Y.val b))‖^2
      rw [eq]
    exact (projected_le (K:=K x) (v:=v x) (z:=v x - w') (by rw [sub_sub_cancel]; exact m)).trans_eq d
  have q := bound _ (sub_starProjection_mem_orthogonal (K:=K y) (v y))
  rw [sub_sub_cancel] at q
  exact q

theorem Same.density_eq (h : Same M.commutant x y)
    (cyc : Cyclic M.toStarSubalgebra a) (r : Param) :
    density M.toStarSubalgebra a x r = density M.toStarSubalgebra a y r := by
  unfold density
  rw [le_antisymm (h.projection_le cyc r) (h.symm.projection_le cyc r)]

variable {N : ℝ → VonNeumannAlgebra H}
    (inc : Monotone (fun t => (N t).toStarSubalgebra))
    (a : H) (ha : ‖a‖ = 1) (cyc : ∀ t, Cyclic (N t).toStarSubalgebra a)

theorem entropy_congr {x y : States H} {l t : ℝ}
    (h : Same (N l).commutant x.val y.val) (ht : l ≤ t) :
    (family inc a ha cyc).entropy spectralMeasure x t =
      (family inc a ha cyc).entropy spectralMeasure y t := by
  have le : (N t).commutant ≤ (N l).commutant := by
    intro T hT
    exact VonNeumannAlgebra.mem_commutant_iff.mpr fun B hb =>
      VonNeumannAlgebra.mem_commutant_iff.mp hT B (inc ht hb)
  have d : (family inc a ha cyc).deficit x t = (family inc a ha cyc).deficit y t :=
    funext ((h.mono le).density_eq (cyc t))
  rw [Graphs.entropy,Graphs.entropy,d]

end
end FromAxioms.RelativeGraph
