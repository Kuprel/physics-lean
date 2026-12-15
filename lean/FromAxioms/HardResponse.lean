import FromAxioms.TreePoles

/-!
# First variation of the hard process

The hard experiment has a direct source z and one input state for each
particle. At zero source and zero soft momentum it is multilinear in its
external states. Away from that point no such restriction is used. The
decomposition of the response into a regular term and one term per input
is a consequence of the chain rule.
-/
namespace FromAxioms.SoftShell
noncomputable section
open Filter Topology
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]

structure Hard (u : ∀ i, X i) where
  read : ℝ → ℝ × (∀ i, X i) → ℂ
  H : ContinuousMultilinearMap ℂ X ℂ
  smooth : ContDiffAt ℝ 2 (Function.uncurry read) (0, 0, u)
  base : ∀ᶠ x in 𝓝 u, read 0 (0, x) = H x

namespace Hard
variable {u : ∀ i, X i} (B : Hard u)

def K (t : ℝ) := fderiv ℝ (B.read t) (0, u)

def internal (t : ℝ) := B.K t (1, 0)

theorem smooth_K : DifferentiableAt ℝ B.K 0 := by
  have h : ContDiffAt ℝ 1 B.K 0 := ContDiffAt.fderiv (f := B.read)
    (g := fun _ => (0, u)) B.smooth contDiffAt_const (by norm_num)
  exact h.differentiableAt one_ne_zero

theorem regular : ContinuousAt B.internal 0 :=
  (B.smooth_K.clm_apply (differentiableAt_const _)).continuousAt

theorem linearizes : ∀ᶠ t in 𝓝 0, HasFDerivAt (B.read t) (B.K t) (0, u) := by
  have h : Tendsto (fun t : ℝ => (t, (0 : ℝ), u)) (𝓝 0) (𝓝 (0, 0, u)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.eventually (B.smooth.eventually (by norm_num))] with t ht
  have hi : DifferentiableAt ℝ (fun y : ℝ × (∀ i, X i) => (t, y)) (0, u) := by fun_prop
  exact ((ht.differentiableAt (by norm_num)).comp (0, u) hi).hasFDerivAt

variable [DecidableEq ι]

def insert (i : ι) (t : ℝ) (x : X i) := B.K t (0, Pi.single i x)

theorem insert_diff (i : ι) {x : ℝ → X i} (h : DifferentiableAt ℝ x 0) :
    DifferentiableAt ℝ (fun t => B.insert i t (x t)) 0 :=
  B.smooth_K.clm_apply ((differentiableAt_const _).prodMk
    ((ContinuousLinearMap.single ℝ X i).differentiableAt.comp 0 h))

theorem insert_smul (i : ι) (t z : ℝ) (x : X i) :
    B.insert i t (z • x) = z • B.insert i t x := by
  unfold insert
  rw [Pi.single_smul, ← map_smul]
  simp

theorem split (t : ℝ) (y : ∀ i, X i) :
    B.K t (1, y) = B.internal t + ∑ i, B.insert i t (y i) := by
  unfold internal insert
  rw [← map_sum, ← map_add]
  congr 1
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]

theorem parallel (i : ι) (c : ℂ) : B.insert i 0 (c • u i) = c * B.H u := by
  let v : ∀ i, X i := Pi.single i (c • u i)
  have hx : HasDerivAt (fun z : ℝ => u + z • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u
  have h := B.linearizes.self_of_nhds.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hx) (by simp)
  have ht : Tendsto (fun z : ℝ => u + z • v) (𝓝 0) (𝓝 u) := by
    simpa using hx.continuousAt.tendsto
  have he : (fun z : ℝ => B.read 0 (0, u + z • v)) =ᶠ[𝓝 0]
      (fun z => B.H u + z • (c * B.H u)) := by
    filter_upwards [ht.eventually B.base] with z hz
    have hu : u + z • v = Function.update u i (u i + (z : ℂ) • c • u i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [v]
      · simp [v, hj]
    rw [hz, hu, B.H.map_update_add, B.H.map_update_smul, B.H.map_update_smul]
    simp [Complex.real_smul]
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const (c * B.H u)).const_add (B.H u)
  exact h.unique (he.hasDerivAt_iff.mpr (by simpa using! hd))

end Hard
end
end FromAxioms.SoftShell
