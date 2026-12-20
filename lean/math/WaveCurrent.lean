import math.ChiralProfile

/-!
# Klein–Gordon current of the extremal scalar waves

The flux through a constant-time slice contains the additional
factor −g^{tt} = x. The time derivative is taken along the
actual coordinate translations.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open AdSNormal Complex
open scoped ComplexConjugate

def dt (f : Field) (p : Point) := deriv (fun s => f (move s 0 p)) 0

def current (f g : Field) (p : Point) : ℂ :=
  I * (conj (f p) * dt g p - conj (dt f p) * g p)

def flux (f g : Field) (p : Point) :=
  (p.1.1 * density p.1.1 p.2.1:ℝ) * current f g p

theorem clock (i : Label) (p : Point) :
    dt (scalar i) p = -(energy i:ℂ) * I * scalar i p := by
  unfold dt
  simp_rw [reading,show turn (charge i) 0 = 1 by simp [turn,phase],mul_one]
  rw [((phase_d (energy i) 0).mul_const (scalar i p)).deriv]
  simp [phase]

theorem current_eigen (i j : Label) (p : Point) :
    current (scalar i) (scalar j) p =
      ((energy i:ℂ) + energy j) * (conj (scalar i p) * scalar j p) := by
  simp only [current,clock,map_mul,map_neg,map_natCast,conj_I]
  linear_combination -((energy i:ℂ) + energy j) * (conj (scalar i p) * scalar j p) * I_sq

theorem diagonal_flux (j : ℕ) {p : Point} (hp : Inside p) :
    flux (scalar (primary j)) (scalar (primary j)) p =
      (((j:ℝ)+2)/2 * (p.1.1^j * (1-p.1.1)) * (p.2.1^(j+2) * (1-p.2.1)):ℝ) := by
  rw [flux,current_eigen,primary_energy,profile j hp,← normSq_eq_conj_mul_self,
    normSq_eq_norm_sq,norm_pow,← pow_mul,Nat.mul_comm, pow_mul,disk_norm hp]
  have x := hp.1.1.ne'
  rw [density,mul_pow,pow_add p.1.1]
  push_cast
  have hz : (p.1.1:ℂ) ≠ 0 := ofReal_ne_zero.mpr x
  field_simp
  ring

theorem delta_turn (i j : Label) (p : Point) (φ : ℝ) :
    flux (scalar i) (scalar j) (move 0 φ p) =
      turn (charge j-charge i) φ * flux (scalar i) (scalar j) p := by
  have a : conj (turn (charge i) φ) * turn (charge j) φ = turn (charge j-charge i) φ := by
    simp only [turn,phase,← exp_conj,map_mul,map_neg,conj_ofReal,conj_I,← exp_add,
      Int.cast_sub,ofReal_neg,ofReal_sub]
    congr 1
    ring
  rw [flux,flux,current_eigen,current_eigen,reading,reading,← a]
  simp only [move,phase,ofReal_zero,mul_zero,exp_zero,one_mul,map_mul]
  ring

end
end Theory.KaluzaKlein
