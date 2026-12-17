import FromAxioms.LightFrontSupport

/-!
# Infinitely many independent transverse modes

Every transverse region with nonempty interior contains a sequence of
disjoint annuli of positive area. The corresponding real indicators give
an infinite orthogonal family. Separability then fixes the Hilbert
dimension, for the whole plane, the ball, and its exterior.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open Metric
open scoped ClosedSubmodule

theorem annuli {S : Set Plane} (h : (interior S).Nonempty) :
    ∃ V : ℕ → Set Plane, (∀ n, V n ⊆ S ∧ MeasurableSet (V n) ∧ 0 < volume (V n) ∧
      volume (V n) < ⊤) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let a := fun n : ℕ => r / ((n:ℝ)+1)
  have pos (n : ℕ) : 0 < a n := by unfold a; positivity
  have anti : StrictAnti a := by
    intro i j hij
    exact div_lt_div_of_pos_left hr (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
  let V := fun n => {p : Plane | a (n+1) < dist p x ∧ dist p x < a n}
  have d {i j : ℕ} (hij : i < j) : Disjoint (V i) (V j) := by
    rw [Set.disjoint_left]
    exact fun _ hp hq => (hp.1.trans hq.2).not_ge (anti.antitone (Nat.succ_le_of_lt hij))
  refine ⟨V,fun n => ?_,fun _ _ hij => (lt_or_gt_of_ne hij).elim d fun l => (d l).symm⟩
  have sub : V n ⊆ ball x r := by
    intro p hp
    exact hp.2.trans_le (by simpa [a] using anti.antitone (Nat.zero_le n))
  have c : Continuous (fun p : Plane => dist p x) := continuous_id.dist continuous_const
  have o : IsOpen (V n) := (isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)
  have b : (V n).Nonempty := by
    obtain ⟨t,ht,hs⟩ := exists_between (anti (Nat.lt_succ_self n))
    have e : dist (x + (t,0)) x = t := by
      rw [dist_eq_norm,add_sub_cancel_left,Prod.norm_def,Real.norm_eq_abs,
        abs_of_pos ((pos _).trans ht),norm_zero,max_eq_left ((pos _).trans ht).le]
    exact ⟨x+(t,0),by simpa only [V,mem_ofPred_eq,e] using And.intro ht hs⟩
  exact ⟨sub.trans k,o.measurableSet,o.measure_pos volume b,
    (measure_mono sub).trans_lt measure_ball_lt_top⟩

scoped instance partHilbert (S : Set Plane) : InnerProductSpace ℝ (realPart S) :=
  Submodule.innerProductSpace (𝕜:=ℝ) (E:=K) (realPart S)

scoped instance allHilbert : InnerProductSpace ℝ realAll := partHilbert univ

theorem independent_indicators {S : Set Plane} (h : (interior S).Nonempty) :
    ∃ v : ℕ → realPart S, LinearIndependent ℝ v := by
  obtain ⟨V,k,d⟩ := annuli h
  let u := fun n => indicatorConstLp 2 (k n).2.1 (k n).2.2.2.ne (1:ℂ)
  have e (n) : ⇑(u n) =ᵐ[volume] (V n).indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn
  have m (n) : u n ∈ realPart S := by
    constructor
    · apply Lp.ext
      filter_upwards [star_ae (u n),e n] with p a b
      by_cases hp : p ∈ V n <;> simp [a,b,hp]
    filter_upwards [e n] with p a b
    exact a.trans (indicator_of_notMem (fun h => b ((k n).1 h)) _)
  let v : ℕ → realPart S := fun n => ⟨u n,m n⟩
  have inner (i j : ℕ) : ⟪v i,v j⟫_ℝ = volume.real (V i ∩ V j) := by
    change (⟪u i,u j⟫_ℂ).re = _
    exact congrArg Complex.re
      (L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜:=ℂ)
        (k i).2.1 (k j).2.1 (k i).2.2.2.ne (k j).2.2.2.ne)
  refine ⟨v,linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) (fun i j hij => ?_)⟩
  · rw [← real_inner_self_pos,inner,inter_self]
    exact ENNReal.toReal_pos (k i).2.2.1.ne' (k i).2.2.2.ne
  change ⟪v i,v j⟫_ℝ = 0
  rw [inner,Set.disjoint_iff_inter_eq_empty.mp (d hij)]
  simp

theorem countably_many {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] (b : HilbertBasis I ℝ E) :
    Countable I := by
  have d : (univ : Set I).PairwiseDisjoint (fun i => ball (b i) (1/2)) := by
    intro i _ j _ hij
    apply ball_disjoint_ball
    have h := norm_inner_le_norm (𝕜 := ℝ) (b i) (b i - b j)
    rw [inner_sub_right,b.orthonormal.2 hij,sub_zero,real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at h
    rw [dist_eq_norm]
    norm_num at h ⊢
    exact h
  exact Set.countable_univ_iff.mp (d.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun _ _ => nonempty_ball.mpr (by norm_num)))

theorem modes {S : Set Plane} (hs : MeasurableSet S) (h : (interior S).Nonempty) :
    Nonempty (HilbertBasis ℕ ℝ (realPart S)) := by
  let : CompleteSpace (realPart S) := (real_closed hs).completeSpace_coe
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℝ (realPart S)
  let : Countable s := countably_many b
  let : Infinite s := by
    constructor
    intro fs
    let : Fintype s := Fintype.ofFinite s
    let : Module.Finite ℝ (realPart S) := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    obtain ⟨v,hv⟩ := independent_indicators h
    exact Module.Finite.not_linearIndependent_of_infinite v hv
  let e : ℕ ≃ s := Classical.choice (inferInstance : Nonempty (ℕ ≃ s))
  refine ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_⟩
  rw [e.surjective.range_comp,b.dense_span]

def basis {S : Set Plane} (hs : MeasurableSet S) (h : (interior S).Nonempty) :=
  Classical.choice (modes hs h)

def realEquiv {S : Set Plane} (hs : MeasurableSet S) (h : (interior S).Nonempty) :
    realAll ≃ₗᵢ[ℝ] (realPart S) :=
  (basis MeasurableSet.univ (by simp)).repr.trans (basis hs h).repr.symm

end
end FromAxioms.LightFront
