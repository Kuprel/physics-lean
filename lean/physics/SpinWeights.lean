import math.SpinWeights

/-!
# Spin projections and irreducibility for the massive little group

Rotations about z distinguish all n+1 weights. An invariant subspace
therefore contains the individual weight components of each of its
vectors. One other rotation connects each weight to the highest weight
and conversely. This proves irreducibility inside the finite spin space.
-/

namespace Theory.SpinWeights
open SpinPower SpinFrame SpinLittle Matrix
open Complex (I)
noncomputable section

variable {m : ℝ} (hm : 0 < m) {n : ℕ}

def r : ℂ := ↑(Real.sqrt (1/2))

theorem r_sq : r * r = 1/2 := by
  rw [r,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem r_ne : r ≠ 0 := by
  intro h
  have e := r_sq
  rw [h,zero_mul] at e
  norm_num at e

/-- A quarter turn with a constant first row and nonzero first column. -/
def mix : Mat := !![r,r;-r,r]

theorem mix_unitary : mix ∈ SU := by
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose]
  have c : (starRingEnd ℂ) r = r := by simp [r]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mix,Matrix.mul_apply,Fin.sum_univ_two,c,r_sq] <;> ring
  · simp [mix,det_fin_two,r_sq]
    ring

def tilt : Massive hm := (restEquiv hm).symm ⟨mix,mix_unitary⟩

theorem tilt_apply (v : space n) (x : Bits n) :
    (spin hm n (tilt hm) v).1 x = ∑ y, power n mix x y * v.1 y := rfl

/-- The first row of the tilt adds equal contributions on one weight. -/
theorem to_top (k : Fin (n+1)) : (spin hm n (tilt hm) (basis k)).1 0 ≠ 0 := by
  have row (y : Bits n) : power n mix 0 y = r^n := by
    have e (i : Fin n) : mix 0 (y i) = r := by
      generalize y i = a
      fin_cases a <;> rfl
    simp [power,e]
  have pos : 0 < (Finset.univ.filter (fun y : Bits n => weight y = k)).card := by
    obtain ⟨y,e⟩ := SpinPower.onto n k
    exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  simp only [tilt_apply,basis_apply,row,← Finset.mul_sum,Finset.sum_boole]
  exact mul_ne_zero (pow_ne_zero _ r_ne) (by exact_mod_cast pos.ne')

/-- The first column has no zero entries. -/
theorem from_top (x : Bits n) : (spin hm n (tilt hm) (basis 0)).1 x ≠ 0 := by
  simp only [tilt_apply,basis_apply,weight_zero,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (∏ i, mix (x i) 0) ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change mix (x i) 0 ≠ 0
  generalize x i = a
  fin_cases a <;> simp [mix,r_ne]

section Invariant
variable (S : Submodule ℂ (space n))
variable (stable : ∀ h, ∀ v ∈ S, spin hm n h v ∈ S)
include stable

theorem irreducible : S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  obtain ⟨v,hv,nz⟩ := S.ne_bot_iff.mp h
  have coord : ∃ x, v.1 x ≠ 0 := by
    by_contra! all
    exact nz (Subtype.ext (by ext x; exact all x))
  obtain ⟨x,hx⟩ := coord
  have b := basis_mem hm S stable v hv x hx
  have top := basis_mem hm S stable _ (stable (tilt hm) _ b) 0 (to_top hm (weight x))
  rw [(weight_zero _).mpr rfl] at top
  have all (k : Fin (n+1)) : basis k ∈ S := by
    obtain ⟨y,rfl⟩ := SpinPower.onto n k
    exact basis_mem hm S stable _ (stable (tilt hm) _ top) y (from_top hm y)
  right
  apply Submodule.eq_top_iff'.mpr
  intro u
  obtain ⟨z,rfl⟩ := (coefficients n).surjective u
  have decomp : z = ∑ k, z k • (fun j => if j = k then (1:ℂ) else 0) := by
    ext i
    simp [Finset.sum_apply]
  rw [decomp,map_sum]
  apply S.sum_mem
  intro i _
  rw [map_smul]
  exact S.smul_mem _ (all i)

end Invariant
end
end Theory.SpinWeights
