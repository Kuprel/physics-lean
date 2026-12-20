import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

/-!
# A real eigenvalue test near a simple diagonal level without symmetry
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Filter Topology Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def probe (i : ι) (D : Matrix ι ι ℝ) (u v : ι → ℝ) (h y : ℝ) :=
  ((D - (h*y) • (1 : Matrix ι ι ℝ)).adjugate *ᵥ (v-y • u)) i

theorem probe_cont {D : ℝ → Matrix ι ι ℝ} {u v : ℝ → ι → ℝ} {h y : ℝ → ℝ} (i : ι)
    (d : Continuous D) (a : Continuous u) (b : Continuous v)
    (s : Continuous h) (q : Continuous y) :
    Continuous (fun t => probe i (D t) (u t) (v t) (h t) (y t)) :=
  (continuous_apply i).comp (((d.sub ((s.mul q).smul
    (continuous_const (y := (1 : Matrix ι ι ℝ))))).matrix_adjugate).matrix_mulVec
      (b.sub (q.smul a)))

theorem probe_singular {i : ι} {D : Matrix ι ι ℝ} {u v : ι → ℝ} {h y : ℝ}
    (k : D *ᵥ u = h • v) (hu : u i ≠ 0) (e : probe i D u v h y = 0) :
    ∃ w ≠ 0, D *ᵥ w = (h*y) • w := by
  let B := D-(h*y) • (1 : Matrix ι ι ℝ)
  have j : B *ᵥ u = h • (v-y • u) := by
    dsimp only [B]
    rw [sub_mulVec,smul_mulVec,one_mulVec,k,smul_sub,smul_smul]
  have r := congrArg (fun z => (B.adjugate *ᵥ z) i) j
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,
    mulVec_smul,Pi.smul_apply,smul_eq_mul,show (B.adjugate *ᵥ (v-y • u)) i = 0 from e,
    mul_zero] at r
  obtain ⟨w,nw,hw⟩ := exists_mulVec_eq_zero_iff.mpr ((mul_eq_zero.mp r).resolve_right hu)
  dsimp only [B] at hw
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hw
  exact ⟨w,nw,hw⟩

theorem probe_zero (i : ι) (z u v : ι → ℝ) (y : ℝ) :
    probe i (diagonal z) u v 0 y =
      (∏ j ∈ Finset.univ.erase i, z j) * (v i-y*u i) := by
  simp only [probe,zero_mul,zero_smul,sub_zero,adjugate_diagonal,
    mulVec_diagonal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem crossing_interval {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (h : f a*f b < 0) : ∃ y ∈ Icc a b, f y = 0 := by
  rcases mul_neg_iff.mp h with ⟨l,r⟩|⟨l,r⟩
  · exact intermediate_value_Icc' hab hf.continuousOn ⟨r.le,l.le⟩
  exact intermediate_value_Icc hab hf.continuousOn ⟨l.le,r.le⟩


/-- A residual h v with h → 0 at a simple diagonal level of a real matrix
gives a real eigenvalue within C |h|. No normality assumption is needed. -/
theorem real_enclosure {D : ℝ → Matrix ι ι ℝ} {u v : ℝ → ι → ℝ} {h : ℝ → ℝ}
    (i : ι) {z : ι → ℝ} (d : Continuous D) (a : Continuous u) (b : Continuous v)
    (s : Continuous h) (d₀ : D 0 = diagonal z) (s₀ : h 0 = 0)
    (simple : ∀ j, j ≠ i → z j ≠ 0) (hu : u 0 i ≠ 0) (k : ∀ t, D t *ᵥ u t = h t • v t) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ∃ q, (∃ w ≠ 0, D t *ᵥ w = q • w) ∧ |q| ≤ C*|h t| := by
  let p (t y : ℝ) := probe i (D t) (u t) (v t) (h t) y
  let r := v 0 i / u 0 i
  let c := ∏ j ∈ Finset.univ.erase i, z j
  have nz : c ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun j hj => simple j (Finset.mem_erase.mp hj).1
  have neg : p 0 (r-1) * p 0 (r+1) < 0 := by
    have e : v 0 i = r*u 0 i := (div_mul_cancel₀ _ hu).symm
    simp only [p,d₀,s₀,probe_zero,e]
    change (c * (r*u 0 i-(r-1)*u 0 i)) * (c * (r*u 0 i-(r+1)*u 0 i)) < 0
    calc
      _ = -(c*u 0 i)^2 := by ring
      _ < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero (mul_ne_zero nz hu))
  have m (y : ℝ) : Continuous (fun t => p t y) := probe_cont i d a b s continuous_const
  have w := ((m (r-1)).mul (m (r+1))).continuousAt.eventually
    (gt_mem_nhds neg)
  have l := ((continuous_apply i).comp a).continuousAt.eventually_ne hu
  refine ⟨|r|+1,?_⟩
  filter_upwards [w,l] with t wt ht
  have pt : Continuous (p t) :=
    probe_cont i continuous_const continuous_const continuous_const continuous_const continuous_id
  obtain ⟨y,hy,eq⟩ := crossing_interval pt (show r-1 ≤ r+1 by linarith) wt
  refine ⟨h t*y,probe_singular (k t) ht eq,?_⟩
  rw [abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [hy.1,neg_le_abs r],by linarith [hy.2,le_abs_self r]⟩

end
end Theory.PlaneWave.ThreeLoop
