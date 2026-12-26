import Mathlib
import math.Irreducible

/-!
# Detecting a nonzero continuous coefficient by a moment

One proof works for the matrix monomials on SU(2) and the integer
powers on the circle. The multipliers preserving their span in both
directions form a star algebra. Stone–Weierstrass makes this span dense.
-/

namespace Theory.CompactMoments
open MeasureTheory ComplexConjugate
noncomputable section

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X]

def stable (S : Submodule ℂ C(X,ℂ)) (f : C(X,ℂ)) :=
  ∀ g ∈ S, f * g ∈ S

def multipliers (S : Submodule ℂ C(X,ℂ)) : StarSubalgebra ℂ C(X,ℂ) where
  carrier := {f | stable S f ∧ stable S (star f)}
  add_mem' := fun {_ _} a b =>
    ⟨fun g hg => by rw [add_mul]; exact S.add_mem (a.1 g hg) (b.1 g hg),
     fun g hg => by rw [star_add,add_mul]; exact S.add_mem (a.2 g hg) (b.2 g hg)⟩
  mul_mem' := fun {_ _} a b =>
    ⟨fun g hg => by rw [mul_assoc]; exact a.1 _ (b.1 g hg),
     fun g hg => by rw [star_mul,mul_assoc]; exact b.2 _ (a.2 g hg)⟩
  algebraMap_mem' c :=
    ⟨fun g hg => by rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]; exact S.smul_mem _ hg,
     fun g hg => by
       rw [Algebra.algebraMap_eq_smul_one,star_smul,star_one,smul_mul_assoc,one_mul]
       exact S.smul_mem _ hg⟩
  star_mem' := fun {_} a => ⟨a.2,by rw [star_star]; exact a.1⟩

def raises (p : I → C(X,ℂ)) (f : C(X,ℂ)) :=
  ∀ i, ∃ j c, f * p i = (c:ℂ) • p j

omit [CompactSpace X] in
theorem preserves {p : I → C(X,ℂ)} {f : C(X,ℂ)} (a : raises p f) :
    stable (Submodule.span ℂ (Set.range p)) f := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,c,e⟩ := a i
    rw [e]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self j))
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ u v => rw [mul_add]; exact Submodule.add_mem _ u v
  | smul c x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def integrate : C(X,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := ∫ x, f x ∂μ
      map_add' f g := integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' c f := integral_smul c (⇑f) }
    (μ.real Set.univ)
    (fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all μ f.norm_coe_le_norm))

theorem detect [μ.IsOpenPosMeasure] (p : I → C(X,ℂ)) (one : ∃ i, p i = 1)
    (sep : ∀ x y : X, x ≠ y → ∃ f : C(X,ℂ), f x ≠ f y ∧ raises p f ∧ raises p (star f))
    (v : C(X,ℂ)) (x : X) (ne : v x ≠ 0) :
    ∃ i, (∫ t, p i t * v t ∂μ) ≠ 0 := by
  by_contra! zero
  let S := Submodule.span ℂ (Set.range p)
  have h : (multipliers S).topologicalClosure = ⊤ := by
    apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    intro a b d
    obtain ⟨f,q,r,s⟩ := sep a b d
    exact ⟨f,⟨f,⟨preserves r,preserves s⟩,rfl⟩,q⟩
  let F : C(X,ℂ) →L[ℂ] ℂ := (integrate μ).comp (ContinuousLinearMap.mul ℂ _ v)
  have sub : S ≤ LinearMap.ker F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (by
      change integrate μ (v * p i) = 0
      rw [mul_comm]
      exact zero i)
  have q : star v ∈ (multipliers S).topologicalClosure := h.symm ▸ StarSubalgebra.mem_top
  have d : F (star v) = 0 := by
    refine closure_minimal (s := (multipliers S : Set C(X,ℂ)))
      (t := {f | F f = 0}) ?_ (isClosed_eq F.continuous continuous_const) q
    intro f hf
    have hs : (1:C(X,ℂ)) ∈ S := Submodule.subset_span one
    exact sub (show f ∈ S from (mul_one f) ▸ hf.1 1 hs)
  have c : Continuous (fun t => ‖v t‖^2) := by fun_prop
  have pos : 0 < ∫ t, ‖v t‖^2 ∂μ :=
    c.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun _ => sq_nonneg _) (x := x) (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))
  apply pos.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,← integral_complex_ofReal,← d]
  change _ = ∫ t, v t * star (v t) ∂μ
  simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end
end Theory.CompactMoments
