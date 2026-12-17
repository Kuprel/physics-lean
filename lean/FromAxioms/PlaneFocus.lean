import FromAxioms.PlaneSeparation
import FromAxioms.SchwartzApprox

/-!
# Localization without enlarging support

Cutoffs approximate a real plane test in the Schwartz topology. A
nonvanishing additive functional on a compactly supported test must
also be nonzero on some arbitrarily small piece of that test.
-/
namespace FromAxioms.PlaneFocus
open Filter Topology SchwartzMap Metric Finset
open BulkDistribution (Plane Test)
open GreenLimit (E)
open FreeKernel (plane)
open PlaneSeparation (Narrow Separated)
open scoped ContDiff SchwartzMap
noncomputable section

def toEuclidean (f : Test) : 𝓢(E,ℂ) :=
  postcompCLM Complex.ofRealCLM (compCLMOfContinuousLinearEquiv ℝ plane f)
def fromEuclidean : 𝓢(E,ℂ) →L[ℝ] Test :=
  (postcompCLM Complex.reCLM).comp (compCLMOfContinuousLinearEquiv ℝ plane.symm)

theorem inverse (f : Test) : fromEuclidean (toEuclidean f) = f := by
  ext x
  change (↑(f (plane (plane.symm x))) : ℂ).re = _
  rw [plane.apply_symm_apply,Complex.ofReal_re]

def truncate (f : Test) (m : ℕ) : Test :=
  fromEuclidean (SchwartzApprox.truncate (toEuclidean f) m)

theorem read (f : Test) (m : ℕ) (x : Plane) :
    truncate f m x = SchwartzApprox.window m (plane.symm x) * f x := by
  change (SchwartzApprox.window m (plane.symm x) •
    (↑(f (plane (plane.symm x))) : ℂ)).re = _
  rw [plane.apply_symm_apply,Complex.smul_re,Complex.ofReal_re,smul_eq_mul]

theorem compact (f : Test) (m : ℕ) : HasCompactSupport ⇑(truncate f m) := by
  have a : HasCompactSupport (fun x : Plane => SchwartzApprox.window m (plane.symm x)) :=
    (SchwartzApprox.compact_window m).comp_homeomorph plane.symm.toHomeomorph
  rw [show ⇑(truncate f m) = _ from funext (read f m)]
  exact a.mul_right

theorem smaller (f : Test) (m : ℕ) : tsupport ⇑(truncate f m) ⊆ tsupport ⇑f := by
  refine closure_mono fun x h => ?_
  exact right_ne_zero_of_mul (show SchwartzApprox.window m (plane.symm x) * f x ≠ 0 by
    rwa [← read])

theorem tendsto (f : Test) : Tendsto (truncate f) atTop (𝓝 f) := by
  have h := (fromEuclidean.continuous.tendsto _).comp
    (SchwartzApprox.converges (toEuclidean f))
  rw [inverse] at h
  exact h

def Part (f g : Test) := ∀ x, g x ≠ 0 → f x ≠ 0

theorem Part.compact {f g : Test} (p : Part f g) (a : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑g :=
  a.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x => p x)

theorem cut (f : Test) (x : Plane) {r : ℝ} (p : 0 < r) (a : HasCompactSupport ⇑f) :
    ∃ g : Test, Part f g ∧ Part f (f-g) ∧ Narrow r g ∧ ∀ z, dist z x < r/2 → (f-g) z = 0 := by
  let u : ContDiffBump x.1 := ⟨r/2,r,half_pos p,half_lt_self p⟩
  let v : ContDiffBump x.2 := ⟨r/2,r,half_pos p,half_lt_self p⟩
  let b (z : Plane) := u z.1 * v z.2
  have d : ContDiff ℝ ∞ b := (u.contDiff.comp contDiff_fst).mul (v.contDiff.comp contDiff_snd)
  let g := (a.mul_right (f' := b)).toSchwartzMap ((f.smooth ⊤).mul d)
  have e (z : Plane) : g z = f z * b z := rfl
  refine ⟨g,fun z h q => h (by rw [e,q,zero_mul]),
    fun z h q => h (by rw [sub_apply,e,q,zero_mul,sub_zero]),⟨x,?_⟩,?_⟩
  · intro z h
    rw [Prod.dist_eq,max_lt_iff]
    have w := right_ne_zero_of_mul (show f z * (u z.1 * v z.2) ≠ 0 from h)
    exact ⟨lt_of_not_ge fun q => w (mul_eq_zero_of_left (u.zero_of_le_dist q) _),
      lt_of_not_ge fun q => w (mul_eq_zero_of_right _ (v.zero_of_le_dist q))⟩
  intro z h
  rw [Prod.dist_eq,max_lt_iff] at h
  rw [sub_apply,e]
  unfold b
  rw [u.one_of_mem_closedBall (mem_closedBall.mpr h.1.le),
    v.one_of_mem_closedBall (mem_closedBall.mpr h.2.le),one_mul,mul_one,sub_self]

theorem focus (Q : Test → ℂ) (u : ∀ f g, Q (f+g) = Q f + Q g) (f : Test)
    (a : HasCompactSupport ⇑f) (j : Q f ≠ 0) {r : ℝ} (p : 0 < r) :
    ∃ g : Test, Part f g ∧ Narrow r g ∧ Q g ≠ 0 := by
  have cover : tsupport ⇑f ⊆ ⋃ x : Plane, ball x (r/2) := fun z _ =>
    Set.mem_iUnion.mpr ⟨z,mem_ball_self (half_pos p)⟩
  obtain ⟨s,v⟩ := IsCompact.elim_finite_subcover a (fun x => ball x (r/2))
    (fun _ => isOpen_ball) cover
  have b (z) (h : f z ≠ 0) : ∃ x ∈ s, dist z x < r/2 := by
    obtain ⟨x,l⟩ := Set.mem_iUnion.mp (v (subset_tsupport _ h))
    obtain ⟨q,w⟩ := Set.mem_iUnion.mp l
    exact ⟨x,q,mem_ball.mp w⟩
  clear cover v
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have e : f = 0 := by
      ext z
      by_contra n
      obtain ⟨x,h,_⟩ := b z n
      exact notMem_empty x h
    subst f
    have l := u 0 0
    rw [zero_add] at l
    exact (j (by linear_combination -l)).elim
  | @insert x s _ ih =>
    obtain ⟨g,h,k,m,w⟩ := cut f x p a
    by_cases v : Q g = 0
    · have b₁ : Q (f-g) ≠ 0 := by
        have l := u (f-g) g
        rw [sub_add_cancel,v,add_zero] at l
        exact l ▸ j
      have b₂ (z) (l : (f-g) z ≠ 0) : ∃ y ∈ s, dist z y < r/2 := by
        obtain ⟨y,t,d⟩ := b z (k z l)
        rcases mem_insert.mp t with e|e
        · subst y; exact (l (w z d)).elim
        exact ⟨y,e,d⟩
      obtain ⟨w,e,l,d⟩ := ih (f-g) (k.compact a) b₁ b₂
      exact ⟨w,fun z q => k z (e z q),l,d⟩
    exact ⟨g,h,m,v⟩

end
end FromAxioms.PlaneFocus
