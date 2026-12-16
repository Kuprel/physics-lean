import FromAxioms.AsymptoticGap
import FromAxioms.BulkState

/-!
# What the scalar moment state supplies to a spacetime reconstruction

A packet has a finite expansion in separated products of powers of
nonnegative smearings. The positions and the lattice discretizations
may depend on the time. Only an additive loss in separation is allowed.
The proof derives the exponential estimate and spectral gap from that
geometric condition. Construction of the packet space and identification
of its pairings with these bulk observables remain separate requirements.
-/
namespace FromAxioms.BulkReconstruction
open QuarticLattice SchwingerData SchwingerTime SchwingerSpectrum GramCompletion
open BulkState AsymptoticGap Filter Topology
open BulkCorrelations (Sample Apart)
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t)

structure Term where
  factor : ℝ
  M : ℝ
  offset : ℝ
  k : ℕ
  l : ℕ
  f : ℝ → ∀ n, Site n → ℝ
  g : ℝ → ∀ n, Site n → ℝ
  left : ∀ s n, Sample M (f s n)
  right : ∀ s n, Sample M (g s n)
  apart : ∀ᶠ s in atTop, ∀ᶠ n in QuarticTori.sizes, Apart (s-offset) (f s n) (g s n)

def value (u : Term) (s : ℝ) :=
  let F := field ht (u.left s) ^ u.k
  let G := field ht (u.right s) ^ u.l
  u.factor * (state ht (F*G) - state ht F * state ht G)

theorem tail (u : Term) : Tail (1/16) (value ht u) := by
  let C := PowerClustering.coeff (u.M*(u.M+u.M)) u.l u.k * u.M^2 * 110657
  refine ⟨|u.factor| * C*Real.exp (u.offset/16),?_⟩
  filter_upwards [u.apart,eventually_ge_atTop (u.offset+1)] with s h p
  have a := cluster ht (u.left s) (u.right s)
    (show 1 ≤ s-u.offset by linarith only [p]) h u.k u.l
  unfold value
  dsimp only
  rw [abs_mul,abs_of_nonneg a.1]
  refine (mul_le_mul_of_nonneg_left a.2 (abs_nonneg _)).trans_eq ?_
  rw [mul_assoc (|u.factor| * C),← Real.exp_add,show u.offset/16 + -(1/16)*s =
    -(s-u.offset)/16 by ring]
  exact (mul_assoc _ _ _).symm

theorem expansion (u : List Term) : Tail (1/16) (fun s => (u.map (fun x => value ht x s)).sum) := by
  induction u with
  | nil => exact ⟨0,Eventually.of_forall fun _ => by simp⟩
  | cons v u p =>
    simp only [List.map_cons,List.sum_cons]
    exact AsymptoticGap.add (tail ht v) p

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]
  [IsUniformAddGroup B] [ContinuousConstSMul ℂ B]
  {D : Data V B P Q} (L : Regular D) (M : Model D.core)

def Matches : Prop :=
  ∀ f : D.words, ∃ u : List Term, ∀ᶠ s in atTop,
    SchwingerMass.cov L f.val s = (u.map (fun x => value ht x s)).sum

theorem decay (h : Matches ht L) : LargeTime L (1/16) := by
  intro f
  obtain ⟨u,b⟩ := h f
  obtain ⟨c,q⟩ := expansion ht u
  refine ⟨c,?_⟩
  filter_upwards [b,q] with s e w
  rw [e]
  exact w

variable [IsTopologicalAddGroup V]

theorem reconstruct (b : SchwingerMass.Boundary L) (h : Matches ht L)
    {two four : B} (h₂ : (D.W two).re = state ht (sample ht^2))
    (h₄ : (D.W four).re = state ht (sample ht^4)) :
    (D.W four).re - 3*(D.W two).re^2 < 0 ∧
    ∃ U : Stone.Flow M.F,
      IsSelfAdjoint (Stone.generator U) ∧
      (∀ x : (Stone.generator U).domain, 0 ≤ (⟪x.val,Stone.generator U x⟫_ℂ).re) ∧
      (∀ s, U.U s (M.j D.empty.val) = M.j D.empty.val) ∧
      (∀ x, (x,0) ∈ (Stone.generator U).graph → ∃ a : ℂ, x = a • M.j D.empty.val) ∧
      (∀ r ∈ Set.Ioo 0 (1/16:ℝ), (r:ℂ) ∉ EuclideanGap.spectrum (Stone.generator U)) ∧
      (∀ u v : V, ∀ s, Tendsto (fun y => correlator L u v y s) (𝓝[>] 0)
        (𝓝 ⟪M.j u,U.U s (M.j v)⟫_ℂ)) := by
  rw [h₂,h₄]
  exact ⟨(strict ht).1.trans_lt (strict ht).2,
    AsymptoticGap.reconstruct L M b (by norm_num) (decay ht L h)⟩

end
end FromAxioms.BulkReconstruction
