import FromAxioms.RelativeGraphCores
import FromAxioms.NullCutApproximation

/-!
# Constructing the family of modular graphs from nested algebras

The complementary algebra increases with the position of the cut.
The fixed vacuum is cyclic on both sides of each cut. The state can
be any continuous family of unit vectors. These data construct all
the graphs used in the lower semicontinuity argument.
-/

namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant Submodule Set Complex CutEntropy
open scoped InnerProductSpace ClosedSubmodule
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X] {a : H} {M : Algebra H}

theorem Cyclic.scaled (h : Cyclic M a) (r : Param) : Cyclic M (Real.sqrt r • a) := by
  have hp := (Real.sqrt_pos.mpr r.property).ne'
  constructor
  · intro u hu
    apply h.right
    intro T ht
    have e := hu T ht
    rw [T.map_smul_of_tower,← Complex.coe_smul,inner_smul_right] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hp)
  intro v hv
  apply h.left
  intro Y hy
  have e := hv Y hy
  rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hp

omit [CompleteSpace H] in
theorem vec_cont {u v : X → H} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => vec (u x) (v x)) :=
  flat.symm.continuous.comp (hu.prodMk hv)

omit [CompleteSpace H] in
theorem pull {K : H → Submodule ℝ (Pair H)} (c : Core K)
    {ψ : X → H} (p : Continuous ψ) : Core (fun x => K (ψ x)) := by
  intro x v h
  refine closure_mono ?_ (c (ψ x) v h)
  rintro _ ⟨f,hf,g,rfl⟩
  exact ⟨f ∘ ψ,hf.comp p,fun y => g (ψ y),rfl⟩

theorem graph_mono {N : Algebra H} (le : M ≤ N) {ψ : H} :
    generated (direct M a) ψ ≤ generated (direct N a) ψ := by
  apply closure_mono
  exact show span ℝ _ ≤ span ℝ _ from span_le.mpr (by
    rintro _ ⟨T,rfl⟩
    exact subset_span ⟨⟨T.val,le T.property⟩,rfl⟩)

def system (M : ℝ → Algebra H) (inc : Monotone M) (a : H) (ha : ‖a‖ = 1)
    (cyc : ∀ t, Cyclic (M t) a) {ψ : X → H} (p : Continuous ψ) (u : ∀ x, ‖ψ x‖ = 1) :
    Graphs X (Pair H) where
  v x := vec (ψ x) 0
  fixed := vec_cont p continuous_const
  unit x := by simp [vec,u]
  K t r x := generated (direct (M t) (Real.sqrt r • a)) (ψ x)
  project _ _ _ := by infer_instance
  direct t r := pull (generated_core fun T => vec_cont continuous_const (star T.val).continuous) p
  dual t r := by
    simp_rw [cores ((cyc t).scaled r)]
    exact pull (generated_core fun Y => vec_cont Y.val.continuous continuous_const) p
  nested _ _ h _ _ := graph_mono (inc h)
  identity t r x := by
    rw [cores ((cyc t).scaled r)]
    have h1 : (1 : H →L[ℂ] H) ∈ opposite (M t) := by intro T _; simp
    refine ⟨_,generator ⟨1,h1⟩,?_,?_⟩
    · simp [vec,dual,inner_self_eq_norm_sq_to_K,u]
    simp [vec,dual,WithLp.prod_norm_sq_eq_of_L2,u,norm_smul,ha,
      Real.sq_sqrt r.property.le]

end
end FromAxioms.RelativeGraph
