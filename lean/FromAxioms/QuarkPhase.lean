import FromAxioms.QuarkConvention

/-!
# A single CP phase

After rephasing, the first row and column are real. Their five
magnitudes satisfy two sphere equations. Orthogonality and two
cofactors determine the remaining block from these data and one unit
complex number. A quartet detects its imaginary part on the open
chart. An explicit unitary example has a nonzero quartet.
-/
namespace FromAxioms.QuarkPhase
noncomputable section
open Matrix YukawaSpectrum MassRephasing QuarkConvention
open scoped ComplexConjugate
variable {V : CKM}

def parametrization (a b c d e : ℝ) (z : ℂ) : CKM :=
  let t : ℂ := (b : ℂ)^2 + (c : ℂ)^2
  !![(a : ℂ), b, c;
    d, (-a*b*d - c*e*z)/t, (-a*c*d + b*e*z)/t;
    e, (-a*b*e + c*d*z)/t, (-a*c*e - b*d*z)/t]

theorem block (hu : Vᴴ * V = 1) (hf : Front V) :
    weight V * V 1 1 = -(V 0 0)*V 0 1*V 1 0 - V 0 2*V 2 0*V.det ∧
    weight V * V 1 2 = -(V 0 0)*V 0 2*V 1 0 + V 0 1*V 2 0*V.det ∧
    weight V * V 2 1 = -(V 0 0)*V 0 1*V 2 0 + V 0 2*V 1 0*V.det ∧
    weight V * V 2 2 = -(V 0 0)*V 0 2*V 2 0 - V 0 1*V 1 0*V.det := by
  have h₁ := congrArg (fun M : CKM => M 1 0) (mul_eq_one_comm.mp hu)
  have h₂ := congrArg (fun M : CKM => M 2 0) (mul_eq_one_comm.mp hu)
  simp only [Matrix.mul_apply,Fin.sum_univ_three,conjTranspose_apply,hf.top_real,
    Matrix.one_apply,show (1 : Index) ≠ 0 by decide,show (2 : Index) ≠ 0 by decide,
    if_false] at h₁ h₂
  have h₃ := congrArg (fun M : CKM => M 0 2) (minors hu)
  have h₄ := congrArg (fun M : CKM => M 0 1) (minors hu)
  simp [adjugate_fin_three,hf.side_real] at h₃ h₄
  unfold weight
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination V 0 1 * h₁ - V 0 2 * h₃
  · linear_combination V 0 2 * h₁ + V 0 1 * h₃
  · linear_combination V 0 1 * h₂ + V 0 2 * h₄
  · linear_combination V 0 2 * h₂ - V 0 1 * h₄

theorem reconstruct (hu : Vᴴ * V = 1) (hf : Front V) (hw : weight V ≠ 0) :
    V = parametrization ‖V 0 0‖ ‖V 0 1‖ ‖V 0 2‖ ‖V 1 0‖ ‖V 2 0‖ V.det := by
  obtain ⟨x,y,z,w⟩ := block hu hf
  unfold parametrization
  rw [← hf.top 0,← hf.top 1,← hf.top 2,← hf.side 1,← hf.side 2]
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | apply (eq_div_iff hw).mpr
  all_goals rw [mul_comm]
  · exact x
  · exact y
  · exact z
  · exact w

theorem one_phase (hu : Vᴴ * V = 1) :
    ∃ σ τ : Equiv.Perm Index, ∃ p q, Phases p ∧ Phases q ∧
    ∃ a b c d e : ℝ, ∃ z : ℂ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
      a^2 + b^2 + c^2 = 1 ∧ a^2 + d^2 + e^2 = 1 ∧ ‖z‖ = 1 ∧
      change (V.submatrix σ τ) p q = parametrization a b c d e z := by
  obtain ⟨σ,τ,p,q,hp,hq,hW,hf,h⟩ := select V hu
  refine ⟨σ,τ,p,q,hp,hq,_,_,_,_,_,_,norm_nonneg _,norm_nonneg _,norm_nonneg _,
    norm_nonneg _,norm_nonneg _,(spheres hW).1,(spheres hW).2,determinant hW,
    reconstruct hW hf (regular hW hf h)⟩

def quartet (V : CKM) := V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)

theorem invariant {p q : Index → ℂ} (hp : Phases p) (hq : Phases q) (V : CKM) :
    quartet (change V p q) = quartet V := by
  unfold quartet
  simp only [entry,star_mul]
  calc
    _ = V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0) *
        (p 0 * star (p 0)) * (p 1 * star (p 1)) * (q 0 * star (q 0)) * (q 1 * star (q 1)) := by ring
    _ = _ := by rw [cancel (hp 0),cancel (hp 1),cancel (hq 0),cancel (hq 1)]; ring

theorem observable (hu : Vᴴ * V = 1) (hf : Front V) :
    weight V * (quartet V - star (quartet V)) =
      -(V 0 0 * V 0 1 * V 0 2 * V 1 0 * V 2 0) * (V.det - star V.det) := by
  have h := (block hu hf).1
  have hs := congrArg star h
  simp only [weight,star_add,star_pow,star_sub,star_mul,star_neg,hf.top_real,hf.side_real] at hs
  simp only [quartet,weight,star_mul,hf.top_real,hf.side_real]
  unfold weight at h
  linear_combination V 0 0 * V 0 1 * V 1 0 * (h - hs)

def CP (V : CKM) := ∃ p q, Phases p ∧ Phases q ∧ change V p q = V.map star

theorem cp_real (h : CP V) : quartet V = star (quartet V) := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  refine (invariant hp hq V).symm.trans ?_
  rw [he]
  simp only [quartet,Matrix.map_apply,star_mul]
  ring

theorem criterion (hu : Vᴴ * V = 1) (hf : Front V) (h : ∀ i j, V i j ≠ 0) :
    CP V ↔ V.det = star V.det := by
  constructor
  · intro hc
    have he := observable hu hf
    rw [← cp_real hc,sub_self,mul_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
      (neg_ne_zero.mpr (by repeat' first | apply mul_ne_zero | apply h)))
  · intro hz
    refine ⟨fun _ => 1,fun _ => 1,fun i => norm_one,fun i => norm_one,?_⟩
    ext i j
    rw [entry,one_mul,mul_one,Matrix.map_apply]
    have hv := reconstruct hu hf (regular hu hf (.inr h))
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    fin_cases i <;> fin_cases j <;>
      simp [parametrization,show conj V.det = V.det from hz.symm]

/-- A zero entry can be placed at the corner. In that case even the
remaining phase is removable. -/
theorem zero_corner (hu : Vᴴ * V = 1) (hf : Front V) (h : V 0 0 = 0) : CP V := by
  have hn := determinant hu
  have hc : V.det * conj V.det = 1 := cancel hn
  let p : Index → ℂ := ![1,(conj V.det)^2,(conj V.det)^2]
  let q : Index → ℂ := ![V.det^2,1,1]
  refine ⟨p,q,fun i => by fin_cases i <;> simp [p,hn],
    fun i => by fin_cases i <;> simp [q,hn],?_⟩
  ext i j
  rw [entry,Matrix.map_apply]
  have hv := reconstruct hu hf (regular hu hf (.inl h))
  rw [h,norm_zero] at hv
  conv_lhs => arg 1; arg 2; rw [hv]
  conv_rhs => rw [hv]
  fin_cases i <;> fin_cases j <;> simp [p,q,parametrization,div_eq_mul_inv]
  all_goals
    have he : conj V.det ^ 2 * V.det = conj V.det := by
      linear_combination conj V.det * hc
    simp only [mul_assoc,mul_comm,mul_left_comm] at *
    grind

open Complex in
def exampleMatrix : CKM :=
  !![1/3, 2/3, 2/3;
     2/3, -1/6 - I/2, -1/6 + I/2;
     2/3, -1/6 + I/2, -1/6 - I/2]

theorem physical : exampleMatrixᴴ * exampleMatrix = 1 ∧
    (quartet exampleMatrix).im = -2/27 ∧ ¬CP exampleMatrix := by
  have h : (quartet exampleMatrix).im = -2/27 := by
    norm_num [quartet,exampleMatrix,Complex.div_ofNat_re,Complex.div_ofNat_im]
  refine ⟨?_,h,fun c => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleMatrix,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;>
      ring_nf <;> norm_num [Complex.I_sq,map_ofNat]
  · have he := congrArg Complex.im (cp_real c)
    simp [h] at he
    norm_num at he

end
end FromAxioms.QuarkPhase
