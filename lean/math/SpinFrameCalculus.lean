import math.EuclideanGamma

/-!
# Differentiation on a compact family of spin frames

Use right multiplication by exp(t A) for a skew-adjoint generator A.
All differentiations are taken on ambient smooth extensions. Only the
values on the generated closed monoid matter for horizontal derivatives.
-/
namespace Theory.FrameCalculus
open QEDScattering (SpinMatrix)
open Filter Matrix Set
open NormedSpace (exp)
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
abbrev M := SpinMatrix
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def X (a : M) (f : M → V) (g : M) := fderiv ℝ f g (g*a)
def path (g a : M) (t : ℝ) := g * exp (t • a)

@[simp] theorem start (g a : M) : path g a 0 = g := by simp [path]

theorem speed (g a : M) (t : ℝ) : HasDerivAt (path g a) (path g a t * a) t := by
  apply ((hasDerivAt_exp_smul_const a t).const_mul g).congr_deriv
  exact (mul_assoc _ _ _).symm

variable {f : M → V}

theorem differentiate (hf : Differentiable ℝ f) (g a : M) (t : ℝ) :
    HasDerivAt (fun s => f (path g a s)) (X a f (path g a t)) t :=
  (hf _).hasFDerivAt.comp_hasDerivAt t (speed g a t)

theorem smooth (hf : ContDiff ℝ 2 f) (a : M) : ContDiff ℝ 1 (X a f) :=
  (hf.fderiv_right (show 1+1 ≤ (2:WithTop ℕ∞) by norm_num)).clm_apply (by fun_prop)

theorem twice (hf : ContDiff ℝ 2 f) (a b g : M) :
    X a (X b f) g = fderiv ℝ (fderiv ℝ f) g (g*a) (g*b) + X (a*b) f g := by
  have hd := (hf.fderiv_right (show 1+1 ≤ (2:WithTop ℕ∞) by norm_num)).differentiable
    one_ne_zero g
  let B := (ContinuousLinearMap.mul ℝ M).flip b
  have h := hd.hasFDerivAt.clm_apply (B.hasFDerivAt (x := g))
  change HasFDerivAt (X b f) _ g at h
  unfold X
  change fderiv ℝ (X b f) g (g*a) = _
  rw [h.fderiv]
  simp [B,mul_assoc,add_comm]

theorem bracket (hf : ContDiff ℝ 2 f) (a b g : M) :
    X a (X b f) g - X b (X a f) g = X (a*b-b*a) f g := by
  rw [twice hf,twice hf,(hf.contDiffAt.isSymmSndFDerivAt (x := g) (by norm_num)).eq
    (g*a) (g*b),add_sub_add_left_eq_sub]
  simp only [X,mul_sub,map_sub]

variable {J : Type*}
def steps (T : J → M) : Set M := {u | ∃ i t, u = exp ((t:ℝ) • T i)}
def frames (T : J → M) := (Submonoid.closure (steps T)).topologicalClosure

theorem included (T : J → M) (i : J) (t : ℝ) : exp (t • T i) ∈ frames T :=
  Submonoid.le_topologicalClosure _ (Submonoid.subset_closure ⟨i,t,rfl⟩)

variable {T : J → M} {g : M}

theorem path_mem (hg : g ∈ frames T) (i : J) (t : ℝ) : path g (T i) t ∈ frames T :=
  (frames T).mul_mem hg (included T i t)

theorem compact (h : ∀ i, star (T i) = -T i) : IsCompact (frames T : Set M) := by
  have hc : IsCompact (unitary M : Set M) := by
    apply (isCompact_closedBall (0 : M) 1).of_isClosed_subset isClosed_unitary
    intro A ha
    rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary ha]
  have he : Submonoid.closure (steps T) ≤ unitary M := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,t,rfl⟩
    let _ := NormedAlgebra.restrictScalars ℚ ℝ M
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    simp [skewAdjoint.mem_iff,h]
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal he isClosed_unitary)

theorem from_zero (hf : Differentiable ℝ f) (hz : ∀ g ∈ frames T, f g = 0)
    (hg : g ∈ frames T) (i : J) : X (T i) f g = 0 := by
  have h := differentiate hf g (T i) 0
  rw [start] at h
  rw [show (fun s => f (path g (T i) s)) = (fun _ => 0) from
    funext fun s => hz _ (path_mem hg i s)] at h
  exact h.unique (hasDerivAt_const _ _)

theorem constant (hf : Differentiable ℝ f)
    (hz : ∀ i, ∀ g ∈ frames T, X (T i) f g = 0) (hg : g ∈ frames T) : f g = f 1 := by
  have hp (i : J) (t : ℝ) (y : M) (hy : y ∈ frames T) : f (y * exp (t • T i)) = f y := by
    have hd (s : ℝ) := differentiate hf y (T i) s
    have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv.trans (hz i _ (path_mem hy i s))) t 0
    rw [start] at he
    exact he
  have hmul : ∀ u ∈ Submonoid.closure (steps T), ∀ y ∈ frames T, f (y*u) = f y := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem u hu =>
      obtain ⟨i,t,rfl⟩ := hu
      exact hp i t
    | one => simp
    | mul a b ha _ h₁ h₂ =>
      intro y hy
      rw [← mul_assoc,h₂ _ ((frames T).mul_mem hy (Submonoid.le_topologicalClosure _ ha)),h₁ _ hy]
  have hs : (Submonoid.closure (steps T) : Set M) ⊆ {u | f u = f 1} := by
    intro u hu
    simpa using hmul u hu 1 (frames T).one_mem
  exact closure_minimal hs (isClosed_eq hf.continuous continuous_const) hg

end
end Theory.FrameCalculus
