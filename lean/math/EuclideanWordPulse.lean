import math.EuclideanWordCutoffs

/-!
# A two-level test of what can be inferred from finite accuracy
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

namespace Pulse
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open InnerProductSpace

abbrev V := WithLp 2 (ℂ × ℂ)
def ket (x y : ℂ) : V := WithLp.toLp 2 (x,y)
def ground := ket 1 0
def excited := ket 0 1

theorem dot (x y p q : ℂ) :
    ⟪ket x y,ket p q⟫_ℂ = p * conj x + q * conj y := by
  rw [WithLp.prod_inner_apply]
  rfl

theorem norm_sq (x y : ℂ) : ‖ket x y‖^2 = ‖x‖^2 + ‖y‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

theorem unit : ‖ground‖ = 1 := by
  have e : ‖ground‖^2 = 1 := by rw [ground,norm_sq]; simp
  nlinarith [norm_nonneg ground]

def transfer (r : Band) : V →L[ℂ] V :=
  rankOne ℂ ground ground + ((r:ℝ) : ℂ) • rankOne ℂ excited excited

def click : V →L[ℂ] V := (1/2 : ℂ) • rankOne ℂ (ket 1 1) (ket 1 1)

theorem move (r : Band) (x y : ℂ) : transfer r (ket x y) = ket x (r.val * y) := by
  rw [transfer,add_apply,smul_apply,rankOne_apply,rankOne_apply,ground,excited,dot,dot]
  apply WithLp.ofLp_injective
  simp [ket]

theorem read (x y : ℂ) : click (ket x y) = ket ((x+y)/2) ((x+y)/2) := by
  rw [click,smul_apply,rankOne_apply,dot]
  apply WithLp.ofLp_injective
  simp [ket,Prod.ext_iff]
  ring

theorem projection (v : V) : click (click v) = click v := by
  obtain ⟨p,rfl⟩ := (WithLp.equiv 2 (ℂ × ℂ)).symm.surjective v
  change click (click (ket p.1 p.2)) = click (ket p.1 p.2)
  rw [read,read]
  congr 1 <;> ring

theorem transfer_pos (r : Band) : (transfer r).IsPositive :=
  (isPositive_rankOne_self _).add ((isPositive_rankOne_self _).smul_of_nonneg
    (Complex.nonneg_iff.mpr ⟨r.property.1,rfl⟩))

theorem transfer_bound (r : Band) : ‖transfer r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  suffices ∀ x y, ‖transfer r (ket x y)‖ ≤ ‖ket x y‖ from this v.ofLp.1 v.ofLp.2
  intro x y
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),move,norm_sq,norm_sq]
  refine add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) r.property.2

theorem click_pos : click.IsPositive :=
  (isPositive_rankOne_self _).smul_of_nonneg (by rw [Complex.nonneg_iff]; norm_num)

theorem click_bound : ‖click‖ ≤ 1 := by
  rw [click,norm_smul,norm_rankOne,← sq,norm_sq]
  norm_num

def model (r : Band) : Sample ℝ V where
  T := transfer r
  pos := transfer_pos _
  bound := transfer_bound _
  Ω := ground
  normalized := unit
  fixed := by rw [ground,move,mul_zero]
  A := fun _ => click
  positive _ := click_pos
  contraction _ := click_bound

theorem separated (r : Band) (x y : ℂ) (i : ℝ) :
    (model r).letters (some i) (ket x y) =
      ket ((x+r.val*y)/2) (r.val*((x+r.val*y)/2)) := by
  change transfer r (click (transfer r (ket x y))) = _
  rw [move,read,move]

theorem cyclic {r : Band} (h : 0 < r.val) : (model r).Cyclic := by
  intro v e
  obtain ⟨p,rfl⟩ := (WithLp.equiv 2 (ℂ × ℂ)).symm.surjective v
  have a : ⟪ket 1 0,ket p.1 p.2⟫_ℂ = 0 := e []
  have b : ⟪(model r).letters (some 0) (ket 1 0),ket p.1 p.2⟫_ℂ = 0 := e [some 0]
  simp only [dot,map_one,map_zero,mul_one,mul_zero,add_zero] at a
  rw [separated,dot,a] at b
  have z : p.2 = 0 := by simpa [h.ne'] using b
  change ket p.1 p.2 = 0
  rw [a,z]
  rfl

end Pulse

end
end Theory.EuclideanWord
