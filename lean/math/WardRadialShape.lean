import math.WardRadialFrames
import math.WardRadialProfile

/-!
# Two radial functions determine the full tensor

Rotate any nonzero displacement to the time axis. The transverse
coefficient is the common value on the three spatial directions and
the longitudinal correction is a rank-one matrix.
-/
namespace Theory.WardRadial
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real JointShell
open scoped InnerProductSpace Classical

open WilsonAxes
variable {G : Form} {u r : ℝ} {z : Four}

def longitudinal (G : Form) (r : ℝ) := G (along r) last last
def transverse (G : Form) (r : ℝ) := G (along r) 0 0

def primary (G : Form) (u : ℝ) := longitudinal G (√u)
def correction (G : Form) (u : ℝ) := (transverse G (√u) - longitudinal G (√u))/u

theorem columns (R : Frame Index) (i j : Index) :
    ∑ k, R.val k i * R.val k j = if i = j then 1 else 0 := by
  have h := congrArg (fun M : Matrix Index Index ℝ => M i j)
    (Matrix.mem_unitaryGroup_iff'.mp R.property)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply] using h

theorem Covariant.diagonal (h : Covariant G) (p : 0 < r) (k : Index) :
    G (along r) k k = transverse G r +
      (if k = last then longitudinal G r - transverse G r else 0) := by
  by_cases b : k = last
  · subst k
    simp [longitudinal]
  simp [b,h.spatial p b,transverse]

theorem Covariant.rotate (h : Covariant G) (p : 0 < r) (R : Frame Index)
    (e : rot R z = along r) (i j : Index) :
    G z i j = (if i = j then 1 else 0) * transverse G r +
      R.val last i * R.val last j * (longitudinal G r - transverse G r) := by
  have a : z ≠ 0 := fun k => along_ne p (e.symm.trans (by rw [k,map_zero]))
  have m (k : Index) : (∑ l, (R.val k i * R.val l j) * G (along r) k l) =
      (R.val k i * R.val k j) * G (along r) k k := by
    apply Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
    intro l _ b
    rw [h.off_diagonal p b.symm,mul_zero]
  rw [h z a R i j,e]
  simp_rw [m,h.diagonal p,mul_add,mul_ite,mul_zero]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,columns]
  simp

theorem align (p : z ≠ 0) :
    ∃ R : Frame Index, rot R z = along ‖z‖ ∧ ∀ i, R.val last i = ‖z‖⁻¹ * z i := by
  have a := norm_pos_iff.mpr p
  obtain ⟨R,h,e⟩ := turn last (v:=‖z‖⁻¹ • z) (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ a.ne'])
  refine ⟨R,?_,?_⟩
  · rw [along,← h,← map_smul,smul_inv_smul₀ a.ne']
  intro i
  rw [← column,e,real_inner_smul_left,dot_axis]

theorem Covariant.shape (h : Covariant G) (p : z ≠ 0) (i j : Index) :
    G z i j = (if i = j then 1 else 0) * transverse G ‖z‖ -
      z i * z j * correction G (‖z‖^2) := by
  obtain ⟨R,e,a⟩ := align p
  rw [h.rotate (norm_pos_iff.mpr p) R e i j,a,a,correction,sqrt_sq (norm_nonneg _)]
  have v := norm_pos_iff.mpr p
  field_simp
  ring

theorem Covariant.temporal (h : Covariant G) (p : z ≠ 0) :
    G z last last = primary G (‖z‖^2) + (‖z‖^2-z last ^ 2)*correction G (‖z‖^2) := by
  rw [h.shape p,ite_eq_left rfl,primary,correction,sqrt_sq (norm_nonneg _)]
  have v := norm_pos_iff.mpr p
  field_simp
  ring

theorem Covariant.traced (h : Covariant G) (p : 0 < r) :
    ∑ i, G (along r) i i = trace (primary G) (correction G) (r^2) := by
  simp_rw [h.diagonal p]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    trace,primary,correction,sqrt_sq p.le]
  simp [Index,nsmul_eq_mul]
  field_simp
  ring

end
end Theory.WardRadial
