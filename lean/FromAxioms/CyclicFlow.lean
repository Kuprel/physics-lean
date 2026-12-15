import FromAxioms.CyclicIsometry
import FromAxioms.Stone

/-!
# Implementing real symmetries of cyclic families

A continuous invariant Gram kernel gives a strongly continuous unitary
group. No continuity of unbounded fields is required.
-/

namespace FromAxioms.CyclicFlow
noncomputable section
open CyclicIsometry Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {v : J → E}

theorem strong (U : ℝ → E ≃ₗᵢ[ℂ] E) (h : Total v)
    (hc : ∀ s i j, Continuous (fun t => ⟪U s (v i),U t (v j)⟫_ℂ)) (x : E) :
    Continuous (fun t => U t x) := by
  let S : Submodule ℂ E :=
    { carrier := {y | Continuous (fun t => U t y)}
      zero_mem' := by simp; exact continuous_const
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq,map_add] at *
        exact ha.add hb
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq,map_smul] at *
        exact continuous_const.smul ha }
  have closed : IsClosed (S : Set E) := by
    apply IsSeqClosed.isClosed
    intro a y ha hy
    have hu : TendstoUniformly (fun n t => U t (a n)) (fun t => U t y) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with n hn t
      rwa [LinearIsometryEquiv.dist_map,dist_comm]
    exact hu.continuous (Frequently.of_forall ha)
  have hv (i : J) : v i ∈ S := by
    change Continuous (fun t => U t (v i))
    rw [continuous_iff_continuousAt]
    intro s
    apply tendsto_iff_dist_tendsto_zero.mpr
    have c : Continuous (fun t => dist (U t (v i)) (U s (v i))) := by
      have d := hc s i i
      have d' : Continuous (fun t => ⟪U t (v i),U s (v i)⟫_ℂ) := by
        simpa only [Function.comp_def,inner_conj_symm] using Complex.continuous_conj.comp d
      simp only [dist_eq_norm,norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_sub_left,
        inner_sub_right,LinearIsometryEquiv.inner_map_map]
      have k := continuous_const (y := ⟪v i,v i⟫_ℂ) (X := ℝ)
      exact (Complex.continuous_re.comp ((k.sub d).sub (d'.sub k))).sqrt
    simpa using c.tendsto s
  change x ∈ S
  rw [full h closed hv]
  exact Submodule.mem_top

theorem implement (α : ℝ → J → J) (z : ∀ i, α 0 i = i)
    (a : ∀ t s i, α (t+s) i = α t (α s i)) (h : Total v)
    (hg : ∀ t i j, ⟪v (α t i),v (α t j)⟫_ℂ = ⟪v i,v j⟫_ℂ)
    (hc : ∀ i j, Continuous (fun t => ⟪v i,v (α t j)⟫_ℂ)) :
    ∃ U : Stone.Flow E, ∀ t i, U.U t (v i) = v (α t i) := by
  choose T hT using fun t => extension v (fun i => v (α t i)) h (fun i j => (hg t i j).symm)
  have sur (t : ℝ) : Function.Surjective (T t) := by
    change Function.Surjective (T t).toLinearMap
    apply LinearMap.range_eq_top.mp
    apply full h (T t).isometry.isClosedEmbedding.isClosed_range
    intro i
    exact ⟨v (α (-t) i),by change T t _ = _; rw [hT,← a,add_neg_cancel,z]⟩
  let U (t : ℝ) := LinearIsometryEquiv.ofSurjective (T t) (sur t)
  have e (t : ℝ) (i : J) : U t (v i) = v (α t i) := hT t i
  refine ⟨⟨U,?_,?_,strong U h (fun s i j => by simp_rw [e]; exact hc (α s i) j)⟩,e⟩
  · exact determine h (A := T 0) (B := LinearIsometry.id) (fun i => by rw [hT,z]; rfl)
  intro t s
  exact determine h (A := T (t+s)) (B := (T t).comp (T s))
    (fun i => by change T (t+s) _ = T t (T s _); rw [hT,hT,hT,a])

end
end FromAxioms.CyclicFlow
