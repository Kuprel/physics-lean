import math.HaarEstimate
import math.WilsonResampling

/-!
# One grid for both averages in a wall prediction

Uniform approximation permits multiplication on either side.
The same approximation is required after projecting to the hidden
coordinates. Both conditions concern just the original integrands.
-/
namespace Theory.WallMesh
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology WilsonResampling

theorem uniform_grid {X Y J : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [Finite J] {v : ℕ → X} (d : DenseRange v)
    (F : J → C(X,C(Y,ℝ))) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ∃ i : Fin n, ∀ j y, |F j x y - F j (v i.val) y| ≤ δ := by
  let U (x : X) := ⋂ j, {z : X | ‖F j z - F j x‖ < δ}
  have o (x : X) : IsOpen (U x) :=
    isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  have b : (univ : Set X) ⊆ ⋃ k, U (v k) := by
    intro x _
    obtain ⟨k,h⟩ := d.exists_mem_open (o x) ⟨x,by simp [U,p]⟩
    refine mem_iUnion.mpr ⟨k,mem_iInter.mpr fun j => ?_⟩
    change ‖F j x - F j (v k)‖ < δ
    rw [norm_sub_rev]
    exact mem_iInter.mp h j
  obtain ⟨s,t⟩ := isCompact_univ.elim_finite_subcover _ (fun k => o (v k)) b
  filter_upwards [eventually_gt_atTop (s.sup id)] with m q
  intro x
  obtain ⟨k,h⟩ := mem_iUnion.mp (t (mem_univ x))
  obtain ⟨j,w⟩ := mem_iUnion.mp h
  refine ⟨⟨k,lt_of_le_of_lt (Finset.le_sup (f := id) j) q⟩,fun l y => ?_⟩
  have e : ‖F l x - F l (v k)‖ < δ := mem_iInter.mp w l
  have z := (ContinuousMap.norm_coe_le_norm _ y).trans e.le
  rw [Real.norm_eq_abs] at z
  exact z

variable {I G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : ℕ} {δ : ℝ} {A : Set I} {u : Fin n → I → G}
  {f D : C(I → G,ℝ)}

def near (f : C(I → G,ℝ)) (δ : ℝ) (x y : I → G) :=
  ∀ l r, |f (l*x*r) - f (l*y*r)| ≤ δ

def Good (D f : C(I → G,ℝ)) (A : Set I) (u : Fin n → I → G) (δ : ℝ) :=
  ∀ x, ∃ i, near D δ x (u i) ∧ near f δ x (u i) ∧
    near D δ (mask A x) (mask A (u i)) ∧ near f δ (mask A x) (mask A (u i))

def traces (F : C(I → G,ℝ)) (m : C(I → G,I → G)) :
    C(I → G,C((I → G) × (I → G),ℝ)) :=
  (⟨fun p : (I → G) × ((I → G) × (I → G)) => F (p.2.1 * m p.1 * p.2.2),
    by fun_prop⟩ : C((I → G) × ((I → G) × (I → G)),ℝ)).curry

variable [CompactSpace G] [Fintype I] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem eventual {v : ℕ → I → G} (d : DenseRange v) (D f : C(I → G,ℝ)) (A : Set I)
    (p : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Good D f A (fun i : Fin n => v i.val) δ := by
  let m : C(I → G,I → G) := ⟨mask A,mask_continuous A⟩
  let F (b : Bool × Bool) := traces (if b.1 then f else D)
    (if b.2 then m else ContinuousMap.id _)
  filter_upwards [uniform_grid d F p] with n h
  intro x
  obtain ⟨i,a⟩ := h x
  exact ⟨i,fun l r => a (false,false) (l,r),fun l r => a (true,false) (l,r),
    fun l r => a (false,true) (l,r),fun l r => a (true,true) (l,r)⟩

def inner (A : Set I) (f : C(I → G,ℝ)) (x : I → G) : C(I → G,ℝ) :=
  ⟨fun z => f (mask A z * x),f.continuous.comp ((mask_continuous _).mul continuous_const)⟩

theorem covers (h : ∀ z, ∃ i, near f δ (mask A z) (mask A (u i))) (x : I → G) :
    HaarGrid.Covers (inner A f x) u δ := by
  intro z
  obtain ⟨i,e⟩ := h z
  refine ⟨i,fun y => ?_,fun y => ?_⟩
  · simpa only [inner,ContinuousMap.coe_mk,mask_mul,mul_assoc,one_mul] using e 1 (mask A y*x)
  simpa only [inner,ContinuousMap.coe_mk,mask_mul] using e (mask A y) x

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

theorem contract {x y : I → G} (h : near f δ x y) (A : Set I) :
    near (prior μ A f) δ x y := by
  intro l r
  change |(∫ z, inner A f (l*x*r) z ∂μ) - (∫ z, inner A f (l*y*r) z ∂μ)| ≤ δ
  rw [← integral_sub (int_cont μ (inner A f (l*x*r)))
    (int_cont μ (inner A f (l*y*r)))]
  have q (z : I → G) : ‖inner A f (l*x*r) z - inner A f (l*y*r) z‖ ≤ δ := by
    simpa only [inner,ContinuousMap.coe_mk,mul_assoc,Real.norm_eq_abs] using h (mask A z*l) r
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall q)

end
end Theory.WallMesh
