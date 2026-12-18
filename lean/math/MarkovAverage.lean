import math.WilsonChebyshev

/-!
# Conditional means and the covariance lost under coarse graining

A positive unital averaging operator maps continuous observables to
continuous observables. Its failure to preserve a product is exactly
the conditional covariance. The integrated error is positive as a
bilinear form, and is additive under successive changes of scale.
-/

set_option autoImplicit false

namespace Theory.MarkovAverage
noncomputable section
open WilsonChebyshev

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure Law (X : Type*) [TopologicalSpace X] where
  mean : C(X,ℝ) →ₗ[ℝ] ℝ
  one : mean 1 = 1
  pos : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ mean f

variable {a : Law X} {b : Law Y} {c : Law Z}

def Law.variance (a : Law X) : Form C(X,ℝ) where
  pair := LinearMap.mk₂ ℝ (fun f g => a.mean (f*g) - a.mean f * a.mean g)
    (fun _ _ _ => by simp only [add_mul,map_add]; ring)
    (fun _ _ _ => by simp only [smul_mul_assoc,map_smul,smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [mul_add,map_add]; ring)
    (fun _ _ _ => by simp only [mul_smul_comm,map_smul,smul_eq_mul]; ring)
  symm f g := by
    change a.mean (f*g) - a.mean f * a.mean g = a.mean (g*f) - a.mean g * a.mean f
    rw [mul_comm f g,mul_comm (a.mean f)]
  nonneg f := by
    let u := f - a.mean f • (1 : C(X,ℝ))
    have h := a.pos (u*u) (fun x => mul_self_nonneg (u x))
    simp only [u,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      map_sub,map_smul,smul_eq_mul,a.one] at h
    change 0 ≤ a.mean (f*f) - a.mean f * a.mean f
    linarith only [h]

structure Channel (a : Law X) (b : Law Y) where
  op : C(X,ℝ) →ₗ[ℝ] C(Y,ℝ)
  one : op 1 = 1
  pos : ∀ f, (∀ x, 0 ≤ f x) → ∀ y, 0 ≤ op f y
  preserves : ∀ f, b.mean (op f) = a.mean f

namespace Channel
variable (P : Channel a b) (Q : Channel b c)

def same (a : Law X) : Channel a a :=
  ⟨LinearMap.id,rfl,fun _ e => e,fun _ => rfl⟩

def next : Channel a c where
  op := Q.op.comp P.op
  one := by simp only [LinearMap.comp_apply,P.one,Q.one]
  pos _ e := Q.pos _ (P.pos _ e)
  preserves f := (Q.preserves _).trans (P.preserves f)

def remainder (f g : C(X,ℝ)) := P.op (f*g) - P.op f * P.op g

theorem conditional (f g : C(X,ℝ)) (y : Y) :
    P.remainder f g y = P.op ((f - P.op f y • 1) * (g - P.op g y • 1)) y := by
  simp only [remainder,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,map_sub,
    map_smul,P.one,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    ContinuousMap.one_apply,smul_eq_mul]
  ring

theorem square (f : C(X,ℝ)) (y : Y) : 0 ≤ P.remainder f f y := by
  rw [P.conditional]
  apply P.pos
  exact fun x => mul_self_nonneg _


def error : Form C(X,ℝ) where
  pair := LinearMap.mk₂ ℝ (fun f g => b.mean (P.remainder f g))
    (fun _ _ _ => by simp only [remainder,add_mul,map_add,map_sub]; ring)
    (fun _ _ _ => by simp only [remainder,smul_mul_assoc,map_sub,map_smul,smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [remainder,mul_add,map_add,map_sub]; ring)
    (fun _ _ _ => by simp only [remainder,mul_smul_comm,map_sub,map_smul,smul_eq_mul]; ring)
  symm f g := by
    change b.mean (P.remainder f g) = b.mean (P.remainder g f)
    rw [remainder,remainder,mul_comm f g,mul_comm (P.op f)]
  nonneg f := b.pos _ (P.square f)

theorem product (f g : C(X,ℝ)) :
    a.mean (f*g) = b.mean (P.op f * P.op g) + P.error.pair f g := by
  change _ = _ + b.mean (P.remainder f g)
  rw [remainder,map_sub,P.preserves]
  ring

theorem split (f g : C(X,ℝ)) :
    a.variance.pair f g = b.variance.pair (P.op f) (P.op g) + P.error.pair f g := by
  change a.mean (f*g) - a.mean f * a.mean g =
    (b.mean (P.op f * P.op g) - b.mean (P.op f) * b.mean (P.op g)) + _
  rw [P.preserves,P.preserves,P.product]
  ring

theorem decrease (f : C(X,ℝ)) :
    b.variance.pair (P.op f) (P.op f) ≤ a.variance.pair f f := by
  rw [P.split]
  exact le_add_of_nonneg_right (P.error.nonneg f)

theorem mixed_bound (f g : C(X,ℝ)) :
    (a.variance.pair f g - b.variance.pair (P.op f) (P.op g))^2 ≤
      (a.variance.pair f f - b.variance.pair (P.op f) (P.op f)) *
      (a.variance.pair g g - b.variance.pair (P.op g) (P.op g)) := by
  simp only [P.split,add_sub_cancel_left]
  exact P.error.square _ _

theorem compose_remainder (f g : C(X,ℝ)) :
    (P.next Q).remainder f g =
      Q.op (P.remainder f g) + Q.remainder (P.op f) (P.op g) := by
  simp only [remainder,next,LinearMap.comp_apply,map_sub]
  abel

theorem compose_error (f g : C(X,ℝ)) :
    (P.next Q).error.pair f g = P.error.pair f g + Q.error.pair (P.op f) (P.op g) := by
  change c.mean ((P.next Q).remainder f g) =
    b.mean (P.remainder f g) + c.mean (Q.remainder (P.op f) (P.op g))
  rw [compose_remainder,map_add,Q.preserves]



end Channel

section
variable {A : ℕ → Type*} [∀ i, TopologicalSpace (A i)] {N m : ℕ}
  (L : ∀ i, i ≤ N → Law (A i))
  (P : ∀ i (h : i < N), Channel (L (i+1) h) (L i h.le))

/-- Compose all changes of resolution from N down to m. -/
def down (h : m ≤ N) : Channel (L N le_rfl) (L m h) :=
  Nat.decreasingInduction (motive := fun i t => Channel (L N le_rfl) (L i t))
    (fun i e Q => Q.next (P i e)) (Channel.same (L N le_rfl)) h

theorem down_top : down L P (le_refl N) = Channel.same (L N le_rfl) := by
  unfold down
  rw [Nat.decreasingInduction_self]

theorem down_step (h : m < N) :
    down L P h.le = (down L P h).next (P m h) := by
  unfold down
  rw [Nat.decreasingInduction_succ_left _ _ h h.le]

def layer (f g : C(A N,ℝ)) (i : ℕ) : ℝ :=
  if t : i < N then
    (P i t).error.pair ((down L P t).op f) ((down L P t).op g)
  else 0

theorem telescope (h : m ≤ N) (f g : C(A N,ℝ)) :
    (down L P h).error.pair f g = ∑ i ∈ Finset.Ico m N, layer L P f g i := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [down_top,Finset.Ico_self,Finset.sum_empty]
    change (L N le_rfl).mean (f*g - f*g) = 0
    rw [sub_self,map_zero]
  | of_succ m t ih =>
    rw [down_step L P t,Channel.compose_error,ih,Finset.sum_eq_sum_Ico_succ_bot t,
      layer,dif_pos t,add_comm]

theorem variation (h : m ≤ N) (f g : C(A N,ℝ)) :
    ∑ i ∈ Finset.Ico m N, |layer L P f g i| ≤
      √((down L P h).error.pair f f) * √((down L P h).error.pair g g) := by
  rw [telescope,telescope]
  have u (x : C(A N,ℝ)) (i : ℕ) : 0 ≤ layer L P x x i := by
    unfold layer
    split
    · exact Form.nonneg ..
    exact le_rfl
  apply le_trans _ (Real.sum_sqrt_mul_sqrt_le _ (u f) (u g))
  apply Finset.sum_le_sum
  intro i _
  rw [← Real.sqrt_mul (u f i),← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold layer
  split
  · exact Form.square ..
  simp

theorem decomposition (h : m ≤ N) (f g : C(A N,ℝ)) :
    (L N le_rfl).variance.pair f g =
      (L m h).variance.pair ((down L P h).op f) ((down L P h).op g) +
        ∑ i ∈ Finset.Ico m N, layer L P f g i := by
  rw [← telescope L P h]
  exact (down L P h).split _ _


end


end
end Theory.MarkovAverage
