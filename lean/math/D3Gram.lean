import math.D3Measure
import math.D3Beta

/-!
# The one-brane Hermitian form from the phase-space integral

Use normalized area and multiply by the dimension N+1, so the
constant wave is a unit vector. The computation first performs the
angular average and then the radial beta integral for every pair
of holomorphic sections.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Set MeasureTheory PhotonMoments
open scoped ComplexConjugate

def angularGram (N : ℕ) (f g : ℂ → ℂ) (x : ℝ) :=
  ∫ t in Ioo (0:ℝ) 1, (metric N (coordinate x t):ℂ) *
    conj (f (coordinate x t)) * g (coordinate x t)

def gram (N : ℕ) (f g : ℂ → ℂ) :=
  ((N:ℂ)+1) * ∫ x in Ioo (0:ℝ) 1, angularGram N f g x

def powerWeight (N k : ℕ) (x : ℝ) := (x:ℂ)^k * (1-x:ℂ)^(N-k)

variable {N : ℕ}

theorem angular_sum (a b : Fin (N+1) → ℂ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    angularGram N (express a) (express b) x =
      ∑ j, (conj (a j)*b j) * powerWeight N j.val x := by
  let R (j l : ℕ) := (((1-x)^N * Real.sqrt (modulus x)^j *
    Real.sqrt (modulus x)^l : ℝ):ℂ)
  let P (j l : Fin (N+1)) := conj (a j) * b l * R j.val l.val
  have d (t : ℝ) : (metric N (coordinate x t):ℂ) *
      conj (express a (coordinate x t)) * express b (coordinate x t) =
        ∑ j, ∑ l, P j l * harmonic ((l.val:ℤ)-j.val) t := by
    simp only [express,map_sum,map_mul]
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have e := coordinate_pair N j.val l.val x t
    rw [metric_size N hx t] at e ⊢
    change _ = conj (a j) * b l * R j.val l.val * _
    unfold R
    rw [mul_assoc (conj (a j) * b l),← e]
    ring
  have hi (j l : Fin (N+1)) :
      IntegrableOn (fun t => P j l * harmonic ((l.val:ℤ)-j.val) t) (Ioo (0:ℝ) 1) :=
    (harmonic_int _).const_mul _
  rw [angularGram]
  simp_rw [d]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => hi j l))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun l _ => hi j l)]
  simp only [integral_const_mul,angular,sub_eq_zero,Int.natCast_inj,Fin.val_inj,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold P R powerWeight
  have e := density_power (N := N) (k := j.val) (Nat.le_of_lt_succ j.isLt) hx 0
  rw [metric_size N hx 0, sq (Real.sqrt (modulus x) ^ j.val),← mul_assoc] at e
  rw [e]
  push_cast
  rfl

theorem gram_formula (a b : Fin (N+1) → ℂ) :
    gram N (express a) (express b) =
      ∑ j, conj (a j) * b j / (N.choose j.val:ℂ) := by
  rw [gram,setIntegral_congr_fun measurableSet_Ioo (fun _ hx => angular_sum a b hx)]
  have i (j : Fin (N+1)) : IntegrableOn (fun x => conj (a j) * b j * powerWeight N j.val x)
      (Ioo (0:ℝ) 1) := by
    refine (Continuous.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    unfold powerWeight
    fun_prop
  rw [integral_finsetSum _ (fun j _ => i j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,mul_left_comm]
  unfold powerWeight
  rw [beta_choose (Nat.le_of_lt_succ j.isLt),
    div_eq_mul_inv]

end
end Theory.Giant
