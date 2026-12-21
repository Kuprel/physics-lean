import math.WallSearch

/-!
# Completeness for either strict comparison

An arbitrary fixed dense sequence works. The valid inputs at each
accuracy are constrained only by pointwise bounds on the original
functions and the translation mesh. When the compared numbers differ,
sufficiently accurate inputs always decide in the right direction.
-/
namespace Theory.WallSearch
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter WilsonResampling

theorem fine {w : ℝ} (h : 0 < w) {M : ℚ} (p : 0 < M) :
    ∃ δ : ℚ, 0 < δ ∧ 2*(tolerance M δ:ℝ) < w := by
  have z : 0 < (M:ℝ) := by exact_mod_cast p
  have e : 0 < 2*(32*((M:ℝ)^2+2*M)+4) := by positivity
  obtain ⟨δ,b,k⟩ := exists_rat_btwn (div_pos h e)
  refine ⟨δ,by exact_mod_cast b,?_⟩
  unfold tolerance
  push_cast
  linarith only [(lt_div_iff₀ e).mp k]

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {M δ : ℚ} {A : Set I} {v : ℕ → I → G}
  {D g : C(I → G,ℝ)} {f : C(I → G,ℂ)}
  (μ : Measure (I → G)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  (hd : ∀ x, 0 < D x)

theorem either {n : ℕ} {u : Fin n → I → G} {a : Data n} (d : 0 < δ)
    (b : Bounded f M) (h : Valid A u δ D f g a) :
    (2*(tolerance M δ:ℝ) < (∫ x, D x ∂μ)*(optimum μ hd A f - mean μ D g) →
      accepts M δ a = true) ∧
    (2*(tolerance M δ:ℝ) < (∫ x, D x ∂μ)*(mean μ D g - optimum μ hd A f) →
      rejects M δ a = true) := by
  have e := abs_le.mp (accuracy μ hd d b h)
  constructor
  · intro k
    rw [accepts,decide_eq_true_eq]
    exact_mod_cast (show (tolerance M δ:ℝ) < output M δ a by linarith)
  intro k
  rw [rejects,decide_eq_true_eq]
  exact_mod_cast (show (output M δ a:ℝ) < -(tolerance M δ:ℝ) by linarith)

def Pass (v : ℕ → I → G) (A : Set I) (D : C(I → G,ℝ)) (f : C(I → G,ℂ)) (g : C(I → G,ℝ)) :=
  ∃ M : ℚ, Bounded f M ∧ ∃ δ : ℚ, 0 < δ ∧ ∃ n : ℕ, ∃ a : Data n,
    Valid A (fun i : Fin n => v i.val) δ D f g a ∧ accepts M δ a = true

def Fail (v : ℕ → I → G) (A : Set I) (D : C(I → G,ℝ)) (f : C(I → G,ℂ)) (g : C(I → G,ℝ)) :=
  ∃ M : ℚ, Bounded f M ∧ ∃ δ : ℚ, 0 < δ ∧ ∃ n : ℕ, ∃ a : Data n,
    Valid A (fun i : Fin n => v i.val) δ D f g a ∧ rejects M δ a = true

theorem pass_iff (r : DenseRange v) :
    Pass v A D f g ↔ mean μ D g < optimum μ hd A f := by
  constructor
  · rintro ⟨_,b,_,d,_,_,h,q⟩
    exact positive μ hd d b h q
  intro s
  obtain ⟨M,b⟩ := bounded_exists f
  obtain ⟨δ,d,l⟩ := fine (mul_pos (partition_pos μ D hd) (sub_pos.mpr s)) b.1
  obtain ⟨n,a,h⟩ := (valid_eventually r d A D f g).exists
  exact ⟨M,b,δ,d,n,a,h,(either μ hd d b h).1 l⟩

theorem fail_iff (r : DenseRange v) :
    Fail v A D f g ↔ optimum μ hd A f < mean μ D g := by
  constructor
  · rintro ⟨_,b,_,d,_,_,h,q⟩
    exact negative μ hd d b h q
  intro s
  obtain ⟨M,b⟩ := bounded_exists f
  obtain ⟨δ,d,l⟩ := fine (mul_pos (partition_pos μ D hd) (sub_pos.mpr s)) b.1
  obtain ⟨n,a,h⟩ := (valid_eventually r d A D f g).exists
  exact ⟨M,b,δ,d,n,a,h,(either μ hd d b h).2 l⟩

theorem equality_iff (r : DenseRange v) :
    optimum μ hd A f = mean μ D g ↔ ¬Pass v A D f g ∧ ¬Fail v A D f g := by
  rw [pass_iff μ hd r,fail_iff μ hd r,not_lt,not_lt,le_antisymm_iff]

end
end Theory.WallSearch
