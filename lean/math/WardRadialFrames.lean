import math.WilsonAxes
import math.JointShellBounds

/-!
# Reflections and relabelings fixing the time axis

The only symmetric shape invariant under spatial sign changes and
permutations at a time separation is diagonal, with one common
spatial value.
-/
namespace Theory.WardRadial
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real JointShell
open scoped InnerProductSpace Classical

open WilsonAxes
abbrev Index := Fin 4
abbrev Four := WilsonAxes.Vec Index
abbrev Form := Four → Index → Index → ℝ
abbrev last : Index := Fin.last 3

def Covariant (G : Form) :=
  ∀ z, z ≠ 0 → ∀ R : Frame Index, ∀ i j,
    G z i j = ∑ k, ∑ l, (R.val k i * R.val l j) * G (rot R z) k l

theorem column (R : Frame Index) (i j : Index) : rot R (WilsonAxes.axis i) j = R.val j i := by
  simp [rot,Matrix.toEuclideanLin,Matrix.toLpLin_apply,WilsonAxes.axis]

def signed (σ : Equiv.Perm Index) (q : Index → ℝ) (p : ∀ i, q i * q i = 1) :
    Frame Index := by
  let M : Matrix Index Index ℝ := Matrix.of fun i j => if i = σ j then q j else 0
  refine ⟨M,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  ext i j
  simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose,M,Matrix.one_apply,ite_mul]
  by_cases e : i = j
  · subst j
    simp [p]
  simp [e,Ne.symm e]

theorem fix (σ : Equiv.Perm Index) (q : Index → ℝ) (p : ∀ i, q i * q i = 1)
    (a : σ last = last) (b : q last = 1) (r : ℝ) :
    rot (signed σ q p) (r • WilsonAxes.axis last) = r • WilsonAxes.axis last := by
  rw [map_smul]
  congr 1
  apply PiLp.ext
  intro i
  rw [column]
  change (if i = σ last then q last else 0) = _
  simp [a,b,WilsonAxes.axis]

variable {G : Form} {i j : Index} {r : ℝ}

def along (r : ℝ) := r • WilsonAxes.axis last

theorem norm_along (p : 0 < r) : ‖along r‖ = r := by
  rw [along,norm_smul,axis_norm,mul_one,Real.norm_of_nonneg p.le]

theorem along_ne (p : 0 < r) : along r ≠ 0 :=
  norm_pos_iff.mp (by rwa [norm_along p])

theorem Covariant.permute (h : Covariant G) (u : 0 < r)
    (σ : Equiv.Perm Index) (q : Index → ℝ) (p : ∀ i, q i * q i = 1)
    (a : σ last = last) (b : q last = 1) (i j : Index) :
    G (along r) i j = q i * q j * G (along r) (σ i) (σ j) := by
  rw [h _ (along_ne u) (signed σ q p) i j,along,fix σ q p a b]
  simp [signed,ite_mul,mul_ite]

theorem Covariant.negate (h : Covariant G) (u : 0 < r) {k : Index} (b : k ≠ last)
    (i j : Index) :
    G (along r) i j =
      (if i = k then -1 else 1) * (if j = k then -1 else 1) * G (along r) i j := by
  exact h.permute u (Equiv.refl _) (fun i => if i = k then -1 else 1)
    (by intro i; split <;> norm_num) rfl (by simp [Ne.symm b]) i j

theorem Covariant.off_diagonal (h : Covariant G) (u : 0 < r) (e : i ≠ j) :
    G (along r) i j = 0 := by
  by_cases k : i = last
  · have b : j ≠ last := by rw [← k]; exact e.symm
    have a := h.negate u b i j
    simp [e] at a
    linarith
  have a := h.negate u k i j
  simp [Ne.symm e] at a
  linarith

theorem Covariant.spatial (h : Covariant G) (u : 0 < r) (b : i ≠ last) :
    G (along r) i i = G (along r) 0 0 := by
  have z : (0 : Index) ≠ last := by decide
  have a := h.permute u (Equiv.swap i 0) (fun _ => 1) (by simp)
    (Equiv.swap_apply_of_ne_of_ne b.symm z.symm) rfl i i
  simpa using a

end
end Theory.WardRadial
