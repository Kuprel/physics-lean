import FromAxioms.FreeDirac

/-!
# The two energy branches of a free four-spinor

The matrix sign is a self-adjoint involution. At vanishing energy,
possible only at zero momentum and zero mass, we assign the zero
eigenspace to the plus projection. This choice affects no L² vector.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv
open Matrix

theorem energy_sq (m : ℝ) (k : X) : energy m k ^ 2 = m^2 + ∑ i, freq k i ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem energy_physical (m : ℝ) (k : X) :
    energy m k = Real.sqrt (m^2 + (2*Real.pi)^2 * ‖k‖^2) := by
  unfold energy
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  simp [freq,basis,EuclideanSpace.inner_single_right,mul_pow]

set_option maxHeartbeats 650000 in
theorem matrix_square (m : ℝ) (k : X) :
    symbol m k * symbol m k = ((energy m k : ℂ)^2) • (1 : Mat) := by
  rw [← Complex.ofReal_pow,energy_sq,matrix_form,Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp <;> ring

abbrev D (m : ℝ) := multiplier (free m)

theorem square (m : ℝ) (k : X) (v : S) :
    D m k (D m k v) = ((energy m k : ℂ)^2) • v := by
  rw [D,symbol_eq,← _root_.mul_apply_eq_comp,← map_mul,matrix_square,
    map_smul,map_one,_root_.smul_apply,_root_.one_apply_eq_self]

def signOp (m : ℝ) (k : X) : Op :=
  if energy m k = 0 then 1 else (energy m k : ℂ)⁻¹ • D m k

def plus (m : ℝ) (k : X) : Op := (2:ℂ)⁻¹ • (1 + signOp m k)
def minus (m : ℝ) (k : X) : Op := (2:ℂ)⁻¹ • (1 - signOp m k)


theorem sign_sq (m : ℝ) (k : X) (v : S) : signOp m k (signOp m k v) = v := by
  unfold signOp
  split
  · simp
  · rename_i hn
    have h : (energy m k : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [_root_.smul_apply,_root_.smul_apply,map_smul,square,smul_smul,smul_smul,
      show (energy m k : ℂ)⁻¹ * (energy m k : ℂ)⁻¹ * (energy m k : ℂ)^2 = 1 by field_simp,
      one_smul]

theorem signed (m : ℝ) (k : X) (v : S) :
    D m k v = (energy m k : ℂ) • signOp m k v := by
  unfold signOp
  split
  · rename_i hz
    rw [hz,ofReal_zero,zero_smul]
    exact inner_self_eq_zero (𝕜 := ℂ) |>.mp (by
      rw [hermitian m k,square,hz]; simp)
  · rename_i hn
    rw [_root_.smul_apply,smul_inv_smul₀ (by exact_mod_cast hn)]

theorem sign_symm (m : ℝ) (k : X) (v w : S) :
    ⟪signOp m k v,w⟫_ℂ = ⟪v,signOp m k w⟫_ℂ := by
  unfold signOp
  split
  · simp
  · simp only [_root_.smul_apply,inner_smul_left,inner_smul_right,map_inv₀,
      conj_ofReal,D]
    rw [hermitian m k v w]

theorem split (m : ℝ) (k : X) (v : S) : plus m k v + minus m k v = v := by
  simp only [plus,minus,_root_.smul_apply,_root_.add_apply,_root_.sub_apply,
    _root_.one_apply_eq_self]
  module

theorem sign_plus (m : ℝ) (k : X) (v : S) : signOp m k (plus m k v) = plus m k v := by
  simp [plus,sign_sq,add_comm]

theorem sign_minus (m : ℝ) (k : X) (v : S) : signOp m k (minus m k v) = -minus m k v := by
  simp [minus,sign_sq,← smul_neg]

theorem orthogonal (m : ℝ) (k : X) (v w : S) :
    ⟪plus m k v,minus m k w⟫_ℂ = 0 := by
  have he := sign_symm m k (plus m k v) (minus m k w)
  rw [sign_plus,sign_minus,inner_neg_right] at he
  linear_combination he / 2

theorem eigen (m : ℝ) (k : X) (v : S) :
    D m k (plus m k v) = (energy m k : ℂ) • plus m k v ∧
    D m k (minus m k v) = -(energy m k : ℂ) • minus m k v := by
  rw [signed,signed m k (minus _ _ _),sign_plus,sign_minus,smul_neg,neg_smul]
  exact ⟨rfl,rfl⟩


theorem proj (m : ℝ) (k : X) (v : S) :
    plus m k (plus m k v) = plus m k v ∧ minus m k (minus m k v) = minus m k v ∧
    plus m k (minus m k v) = 0 ∧ minus m k (plus m k v) = 0 := by
  have hp (u) : plus m k u = (2:ℂ)⁻¹ • (u + signOp m k u) := rfl
  have hq (u) : minus m k u = (2:ℂ)⁻¹ • (u - signOp m k u) := rfl
  rw [hp (plus m k v),hq (minus m k v),hp (minus m k v),hq (plus m k v),
    sign_plus,sign_minus]
  refine ⟨?_,?_,?_,?_⟩ <;> module

theorem split_norm (m : ℝ) (k : X) (v : S) :
    ‖v‖^2 = ‖plus m k v‖^2 + ‖minus m k v‖^2 := by
  simp only [sq]
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orthogonal m k v v),
    split]

def phase (e t : ℝ) := Complex.exp (-(t:ℂ) * e * I)

theorem phase_norm (e t : ℝ) : ‖phase e t‖ = 1 := by
  simp [phase,Complex.norm_exp]

def mode (m t : ℝ) (k : X) : Op :=
  phase (energy m k) t • plus m k + phase (-energy m k) t • minus m k

theorem branches (m t : ℝ) (k : X) (v : S) :
    plus m k (mode m t k v) = phase (energy m k) t • plus m k v ∧
    minus m k (mode m t k v) = phase (-energy m k) t • minus m k v := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := proj m k v
  simp only [mode,_root_.add_apply,_root_.smul_apply,map_add,map_smul,h₁,h₂,h₃,h₄,
    smul_zero,add_zero,zero_add,and_self]

theorem mode_norm (m t : ℝ) (k : X) (v : S) : ‖mode m t k v‖ = ‖v‖ := by
  have he := split_norm m k (mode m t k v)
  rw [(branches m t k v).1,(branches m t k v).2,norm_smul,norm_smul,
    phase_norm,phase_norm,one_mul,one_mul,← split_norm] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem mode_zero (m : ℝ) (k : X) (v : S) : mode m 0 k v = v := by
  simp [mode,phase,split]

theorem mode_add (m t s : ℝ) (k : X) (v : S) :
    mode m t k (mode m s k v) = mode m (t+s) k v := by
  have hp (e) : phase e t * phase e s = phase e (t+s) := by
    unfold phase
    rw [← Complex.exp_add,ofReal_add]
    congr 1
    ring
  have hv (u t) : mode m t k u = phase (energy m k) t • plus m k u +
      phase (-energy m k) t • minus m k u := rfl
  rw [hv,(branches m s k v).1,(branches m s k v).2,smul_smul,smul_smul,hp,hp,hv]


theorem phase_deriv (e t : ℝ) :
    HasDerivAt (phase e) (phase e t * (-I * (e:ℂ))) t := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
  convert ((h.neg.mul_const (e:ℂ)).mul_const I).cexp using 1 <;> try rfl
  simp [phase]
  ring

theorem mode_deriv (m t : ℝ) (k : X) (v : S) :
    HasDerivAt (fun s => mode m s k v) ((-I) • mode m t k (D m k v)) t := by
  have h := ((phase_deriv (energy m k) t).smul_const (plus m k v)).add
    ((phase_deriv (-energy m k) t).smul_const (minus m k v))
  have h₁ : D m k v = (energy m k : ℂ) • plus m k v + -(energy m k : ℂ) • minus m k v := by
    rw [← (eigen m k v).1,← (eigen m k v).2,← map_add,split]
  convert h using 1 <;> try rfl
  rw [h₁]
  obtain ⟨a,b,c,d⟩ := proj m k v
  simp only [mode,_root_.add_apply,_root_.smul_apply,map_add,map_smul,a,b,c,d,ofReal_neg]
  module


theorem mode_bound (m s t : ℝ) (k : X) (v : S) :
    ‖mode m s k v - mode m t k v‖ ≤ ‖D m k v‖ * ‖s - t‖ := by
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun r => mode m r k v) (f' := fun r => (-I) • mode m r k (D m k v))
    (fun r _ => (mode_deriv m r k v).hasDerivWithinAt)
    (fun r _ => by simp [norm_smul,mode_norm]) (mem_univ t) (mem_univ s)


end
end FromAxioms.DiracHamiltonian
