import checks.CheckWallWideScore

/-!
# Equivalent witnesses in a Wilson box

A detector of either parity can be moved inside the prescribed
patch to witness the other score. Going from the gradient to
ordinary moments uses a bound on the bending of the insertion.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences

variable {g : GaugeGroup} {l : ℕ+} {T W K N : ℕ} {a f : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {ε : ℝ}

variable {w R : ℕ} (σ : Equiv.Perm Axis) (y : Site l)

theorem wide_to_contrast (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (wp : 0 < w) {X : ℝ}
    (q : ((2*w:ℕ):ℝ)^2*X ≤ wideScore ν β z (2*w) f (a.comp (frame σ g y))) :
    ∃ x a', Reads (patch σ x (w*R) T) a' ∧
      X ≤ changeScore σ x ν β (w*R) (gradient f z) a' := by
  rw [wide_read ν β z h ((patch_mem σ y).mp u).2] at q
  obtain ⟨i,_,b⟩ := score_step (by positivity) q
  obtain ⟨x,p,d⟩ := contrast_place ν β z σ y h e u f i (1/((2*w:ℕ):ℝ))
  exact ⟨x,_,p,b.trans_eq d.symm⟩

theorem contrast_to_wide (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (v : InSlab T f)
    (wp : 0 < w) (k : 0 < K) (n : 0 < N) {X : ℝ} (p : 0 < X)
    (t : 256*rp ν β (gradient f z) (gradient f z) ≤ (N:ℝ)^2*X)
    (s : 16*((2*w:ℕ):ℝ)^2*rp ν β (gradient (gradient f z) z) (gradient (gradient f z) z) ≤
      (K:ℝ)^2*X)
    (q : X ≤ changeScore σ y ν β (w*R) (gradient f z) a) :
    ∃ x a', Reads (patch σ x (w*R) T) a' ∧
      ((2*w:ℕ):ℝ)^2*(WallDifferences.scale K N ^ 2*X) ≤
        wideScore ν β z (2*w) f (a'.comp (frame σ g x)) := by
  let D := a.comp (frame σ g y)
  have b : OnWalls T D := ((patch_mem σ y).mp u).2
  have l₀ := reflection_positive ν β h _ (in_half b)
  have c := contrast_at ν β z σ y h e u f 1
  simp only [one_smul,mul_one,one_pow,one_mul] at c
  rw [c] at q
  have f₁ : InSlab T (gradient f z) := v.sub (half_move z v)
  have f₂ : InSlab T (gradient (gradient f z) z) := f₁.sub (half_move z f₁)
  have d (i : ℕ) : |32 * rise (observe ν β z f D) 1 i| ≤ (N:ℝ)*(X+rp ν β D D) := by
    rw [rise_reading,show (32:ℝ) = 2*16 by norm_num]
    exact mixed_cost ν β z h f₁ b (by positivity)
      (by norm_num; exact t) i
  have j (i : ℕ) : |8*((2*w:ℕ):ℝ) * (rise (observe ν β z f D) 1 (i+1)-
      rise (observe ν β z f D) 1 i)| ≤ (K:ℝ)*(X+rp ν β D D) := by
    rw [second_reading,show 8*((2*w:ℕ):ℝ) = 2*(4*((2*w:ℕ):ℝ)) by ring]
    exact mixed_cost ν β z h f₂ b (by positivity)
      (by rw [mul_pow,show (4:ℝ)^2=16 by norm_num]; exact s) (i+1)
  obtain ⟨i,r,high⟩ := detect_score (by positivity) (add_pos_of_pos_of_nonneg p l₀) k n q d j
  obtain ⟨x,o,id⟩ := place z σ y e u i r
  refine ⟨x,r • a,o,?_⟩
  rw [show (r • a).comp (frame σ g x) = r • copiesAt z D i from
    congrArg (r • ·) id,wide_place ν β z h b]
  exact high

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.wide_to_contrast
#print axioms WilsonPublicCheck.SideMirror.contrast_to_wide
