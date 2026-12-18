import math.WilsonBarriers
import math.WilsonMixture

/-!
# Uniform layer loss for bounded local changes of a density

The incoming weight can depend arbitrarily on links outside the
current patch. Only separation between successive heights is needed.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : C(I → G,ℝ)} (p : ∀ x, 0 < D x)

open MarkovAverage WilsonWalk


include p in
theorem LocalCost.reward {S : Set I} {K : ℝ} {w f : C(I → G,ℝ)} (c : LocalCost D S K)
    (a : Uses S f) (b : Uses Sᶜ w) (z : ∀ x, 0 ≤ f x) (q : ∀ x, 0 ≤ w x) :
    (exp (-K) * ∫ x, f x ∂μ) * mean μ D w ≤ mean μ D (w*f) := by
  obtain ⟨E,e,h,j⟩ := c.majorant p
  have o : Uses Sᶜ (E*w) := by
    intro x y d
    simp only [ContinuousMap.mul_apply,e x y d,b x y d]
  have t := independent μ 1 (fun _ => zero_lt_one) S (constant_ratio S) a o
  change mean μ 1 (f*(E*w)) - mean μ 1 f * mean μ 1 (E*w) = 0 at t
  simp only [mean_haar,sub_eq_zero] at t
  rw [mul_assoc,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ (partition_pos μ D p)
  rw [mul_left_comm,mean_scaled μ D p,mul_left_comm _ (exp K),mean_scaled μ D p]
  have i : (∫ x, (D*w) x ∂μ) ≤ ∫ x, (E*w) x ∂μ :=
    integral_mono (int_cont μ (D*w)) (int_cont μ (E*w))
      (fun x => mul_le_mul_of_nonneg_right (h x) (q x))
  apply le_trans (mul_le_mul_of_nonneg_left i (integral_nonneg z))
  rw [← t,← integral_const_mul]
  apply integral_mono (int_cont μ (f*(E*w))) ((int_cont μ (D*(w*f))).const_mul _)
  intro x
  simp only [ContinuousMap.mul_apply]
  calc
    _ = E x * (w x * f x) := by ring
    _ ≤ exp K * D x * (w x * f x) :=
      mul_le_mul_of_nonneg_right (j x) (mul_nonneg (q x) (z x))
    _ = _ := by ring


def rewardLayers {X : Type*} {height : X → ℕ} {δ : X → C(I → G,ℝ)} {R : ℕ}
    {η : ℝ} (ν : Law (I → G)) (S : X → Set I)
    (sep : ∀ x y, height y + R ≤ height x → Disjoint (S x) (S y))
    (u : ∀ x, Uses (S x) (δ x)) (l : ∀ x ω, δ x ω ≤ 1)
    (gain : ∀ x (w : C(I → G,ℝ)), Uses (S x)ᶜ w → (∀ ω, 0 ≤ w ω) →
      η * ν.mean w ≤ ν.mean (w*δ x)) : Layers ν height δ R η where
  eligible j w := (∀ ω, 0 ≤ w ω) ∧ ∀ y, height y ≤ j*R → Uses (S y)ᶜ w
  start _ := ⟨fun _ => zero_le_one,fun _ _ _ _ _ => rfl⟩
  positive _ _ h := h.1
  relax j _ h := ⟨h.1,fun y e => h.2 y (e.trans
    (Nat.mul_le_mul_right R (Nat.le_succ j)))⟩
  keep j w h x e := by
    refine ⟨fun ω => sub_nonneg.mpr (mul_le_of_le_one_right (h.1 ω) (l x ω)),?_⟩
    intro y hy
    have o := sep x y (by rw [e,Nat.succ_mul]; exact Nat.add_le_add_right hy R)
    have t := (u x).mono (show S x ⊆ (S y)ᶜ from fun _ b => disjoint_left.mp o b)
    have q := h.2 y (hy.trans (Nat.mul_le_mul_right R (Nat.le_succ j)))
    intro ω ω' b
    simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,t _ _ b,q _ _ b]
  drop j w h x e := by
    rw [map_sub,sub_mul,one_mul]
    exact sub_le_sub_left (gain x w (h.2 x e.le) h.1) _

include p in
def localLayers {X : Type*} {height : X → ℕ} {δ : X → C(I → G,ℝ)} {R : ℕ}
    {K a : ℝ} (ν : Law (I → G)) (v : ν.mean = mean μ D) (S : X → Set I)
    (sep : ∀ x y, height y + R ≤ height x → Disjoint (S x) (S y))
    (cost : ∀ x, LocalCost D (S x) K) (u : ∀ x, Uses (S x) (δ x))
    (z : ∀ x ω, 0 ≤ δ x ω) (l : ∀ x ω, δ x ω ≤ 1)
    (mass : ∀ x, (∫ ω, δ x ω ∂μ) = a) :
    Layers ν height δ R (exp (-K)*a) :=
  rewardLayers ν S sep u l (by
    intro x w e h
    have i := (cost x).reward μ p (u x) e (z x) h
    rwa [mass x,← v] at i)


include p in
omit [μ.IsMulRightInvariant] in
/-- The choice of shift may depend on all the links. Each candidate
is a fixed left translation, so summing over them costs only their
number. No measurable selector is needed. -/
theorem shift_reward {J : Type} [Fintype J] [Nonempty J] {r : ℝ} (g : J → I → G)
    {w f : C(I → G,ℝ)} (z : ∀ x, 0 ≤ f x) (q : ∀ x, 0 ≤ w x)
    (i : ∀ j x, w (g j*x) = w x)
    (t : ∀ x, ∃ j, r * D x ≤ D (g j*x) * f (g j*x)) :
    (r / Fintype.card J) * mean μ D w ≤ mean μ D (w*f) := by
  let B := D*(w*f)
  have a (j : J) : Integrable (fun x => B (g j*x)) μ :=
    int_cont μ ⟨_,B.continuous.comp (continuous_const.mul continuous_id)⟩
  have e (x : I → G) : r * (D*w) x ≤ ∑ j, B (g j*x) := by
    obtain ⟨j,h⟩ := t x
    apply le_trans _ (Finset.single_le_sum (f := fun l => B (g l*x))
      (fun l _ => mul_nonneg (p _).le (mul_nonneg (q _) (z _))) (Finset.mem_univ j))
    simp only [B,ContinuousMap.mul_apply,i]
    rw [← mul_assoc,mul_left_comm (D (g j*x)),mul_comm (w x)]
    exact mul_le_mul_of_nonneg_right h (q x)
  have v := integral_mono ((int_cont μ (D*w)).const_mul r)
    (integrable_finsetSum _ (fun j _ => a j)) e
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => a j)] at v
  simp only [integral_mul_left_eq_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (Fintype.card J : ℝ)]
  apply le_of_mul_le_mul_left _ (partition_pos μ D p)
  rw [mul_left_comm,mean_scaled μ D p,mul_left_comm _ (Fintype.card J : ℝ),mean_scaled μ D p]
  exact v


end
end Theory.WilsonResampling
