import math.AdSHyperboloid

/-!
# A global product chart for the topology of SL(2,ℝ)
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

abbrev Punctured := {z : ℂ // z ≠ 0}

def first (g : SL) : ℂ := ⟨g.val 0 0,g.val 1 0⟩

theorem first_ne (g : SL) : first g ≠ 0 := by
  intro e
  have a : g.val 0 0 = 0 := congrArg Complex.re e
  have b : g.val 1 0 = 0 := congrArg Complex.im e
  have h := g.2
  rw [det_fin_two,a,b] at h
  simp at h

def parallel (g : SL) : ℝ := (g.val 0 0*g.val 0 1+g.val 1 0*g.val 1 1) /
    Complex.normSq (first g)

def columns (z : ℂ) (t : ℝ) : Mat :=
  !![z.re,t*z.re-z.im/Complex.normSq z; z.im,t*z.im+z.re/Complex.normSq z]

theorem column_det (z : Punctured) (t : ℝ) : (columns z.val t).det = 1 := by
  have h := Complex.normSq_pos.mpr z.2
  simp [columns,det_fin_two]
  field_simp
  rw [Complex.normSq_apply]
  ring

def rebuild (z : Punctured) (t : ℝ) : SL := ⟨columns z.val t,column_det z t⟩

theorem first_rebuild (z : Punctured) (t : ℝ) : first (rebuild z t) = z.val := rfl

theorem parallel_rebuild (z : Punctured) (t : ℝ) : parallel (rebuild z t) = t := by
  have h := Complex.normSq_pos.mpr z.2
  rw [parallel,first_rebuild]
  simp [rebuild,columns]
  field_simp
  rw [Complex.normSq_apply]
  ring

theorem recovered (g : SL) :
    rebuild ⟨first g,first_ne g⟩ (parallel g) = g := by
  apply Subtype.ext
  have h := Complex.normSq_pos.mpr (first_ne g)
  have d := g.2
  rw [det_fin_two] at d
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · change parallel g * g.val 0 0 - g.val 1 0 / Complex.normSq (first g) = g.val 0 1
    rw [parallel]
    field_simp
    simp only [Complex.normSq_apply,first]
    linear_combination g.val 1 0 * d
  · rfl
  · change parallel g * g.val 1 0 + g.val 0 0 / Complex.normSq (first g) = g.val 1 1
    rw [parallel]
    field_simp
    simp only [Complex.normSq_apply,first]
    linear_combination -g.val 0 0 * d

theorem entry_cont (i j : Fin 2) : Continuous (fun g : SL => g.val i j) :=
  (continuous_subtype_val : Continuous (fun g : SL => g.val)).matrix_elem i j

theorem first_cont : Continuous first := by
  apply ((Complex.continuous_ofReal.comp (entry_cont 0 0)).add
    ((Complex.continuous_ofReal.comp (entry_cont 1 0)).mul (continuous_const (y := Complex.I)))).congr
  exact fun g => Complex.re_add_im (first g)

theorem parallel_cont : Continuous parallel :=
  ((entry_cont 0 0 |>.mul (entry_cont 0 1)).add ((entry_cont 1 0).mul (entry_cont 1 1))).div
    (Complex.continuous_normSq.comp first_cont) (fun g => (Complex.normSq_pos.mpr (first_ne g)).ne')

theorem rebuild_cont : Continuous (fun p : Punctured × ℝ => rebuild p.1 p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Punctured × ℝ => columns p.1.val p.2)
  have h (p : Punctured × ℝ) : Complex.normSq p.1.val ≠ 0 :=
    (Complex.normSq_pos.mpr p.1.2).ne'
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [columns] <;> fun_prop (disch := exact h)

def productChart : SL ≃ₜ Punctured × ℝ where
  toFun g := (⟨first g,first_ne g⟩,parallel g)
  invFun p := rebuild p.1 p.2
  left_inv := recovered
  right_inv p := Prod.ext (Subtype.ext (first_rebuild p.1 p.2)) (parallel_rebuild p.1 p.2)
  continuous_toFun := (first_cont.subtype_mk first_ne).prodMk parallel_cont
  continuous_invFun := rebuild_cont


end
end Theory.AdSGlobal
