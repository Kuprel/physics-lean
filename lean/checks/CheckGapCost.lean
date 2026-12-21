import checks.CheckGapLocal

/-!
# The vacuum norm grows at most as the number of translated tiles
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay TraceHeat WilsonTime Metric
open scoped ContDiff
variable {d R s : ℝ} {n : ℕ}

theorem along_eq (t : ℝ) : along t = t • along 1 := by
  ext i
  simp [along,PiLp.single_apply,mul_ite]

theorem along_sub (x : Spacetime) (s : ℝ) :
    time (x-along s) = time x - s ∧ spatial (x-along s) = spatial x := by
  rw [sub_eq_add_neg,show -along s = along (-s) by rw [along_eq s,along_eq (-s),neg_smul]]
  exact along_add x _

theorem translated (T : Hierarchy C) (z : Spacetime) (f : YangMills.TestFunction) (x : Spacetime) :
    T.theory.poincare.onTests (T.theory.poincare.pureTranslation z) f x = f (x-z) := by
  rw [T.theory.poincare.pullback,(T.theory.poincare.translationCoordinates _).1,
    (T.theory.poincare.translationCoordinates _).2,inv_one]
  rfl

theorem charge_moves (h : T.Reconstructed) (P : Phases T) (s : ℝ) (n : ℕ) :
    create T (charge T s n) =
      T.theory.translations.operator (along s) (create T (charge T 0 n)) := by
  rw [charge_state,charge_state,shift_centered h,field,field,move_field,translations_selected P]
  have e : T.theory.poincare.onTests (T.theory.poincare.pureTranslation (along s))
      (packet 0 n n) = packet s n n := by
    apply SchwartzMap.ext
    intro x
    rw [translated,packet_apply,packet_apply,(along_sub _ _).1,(along_sub _ _).2,
      pulse_apply,pulse_apply,sub_zero]
  rw [e]

def tile (T : Hierarchy C) (n : ℕ) (p : Grid n) :=
  T.theory.poincare.onTests (T.theory.poincare.pureTranslation (Sparse.site (shift n p) 0))
    (packet 0 0 1)

theorem packet_sum (T : Hierarchy C) (n : ℕ) :
    packet 0 n n = ∑ p : Grid n, tile T n p := by
  apply SchwartzMap.ext
  intro x
  rw [packet_apply,cutoff_sum,Finset.sum_mul,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  have a (z : Spacetime) : spatial (x-z) = spatial x - spatial z := rfl
  have b (z : Spacetime) : time (x-z) = time x - time z := rfl
  rw [tile,translated,packet_apply,a,b,Sparse.site_space,Sparse.site_time,sub_zero]

def cost (T : Hierarchy C) := ‖created T (packet 0 0 1)‖

theorem norm_tile (h : T.Reconstructed) (P : Phases T) (n : ℕ) (p : Grid n) :
    ‖created T (tile T n p)‖ = cost T := by
  let z := Sparse.site (shift n p) 0
  let w : Word T := [(density T,packet 0 0 1)]
  have u := translation_word T.theory h.axioms (translations_selected P) z w
  change T.theory.translations.operator z (created T (packet 0 0 1)) =
    created T (tile T n p) at u
  rw [← u,T.theory.translations.unitary]
  rfl

theorem norm_field (h : T.Reconstructed) (P : Phases T) (n : ℕ) :
    ‖create T (field T 0 n)‖ ≤ (2*(n:ℝ))^3 * cost T := by
  have e : create T (field T 0 n) = ∑ p : Grid n, created T (tile T n p) := by
    rw [create,field,packet_sum T,map_sum,LinearMap.sum_apply,Submodule.coe_sum]
    rfl
  rw [e]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_tile h P,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp [Grid]

theorem norm_charge (h : T.Reconstructed) (P : Phases T) (n : ℕ) :
    ‖create T (charge T 0 n)‖ ≤ 2*((2*(n:ℝ))^3 * cost T) := by
  rw [charge_state,centered]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,h.axioms.w1.domain.normalizedVacuum,mul_one]
  have b := norm_inner_le_norm (𝕜 := ℂ) T.theory.fields.vacuum.val (create T (field T 0 n))
  rw [h.axioms.w1.domain.normalizedVacuum,one_mul] at b
  linarith only [b,norm_field h P n]

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.along_eq
#print axioms WilsonPublicCheck.Charge.along_sub
#print axioms WilsonPublicCheck.Charge.translated
#print axioms WilsonPublicCheck.Charge.charge_moves
#print axioms WilsonPublicCheck.Charge.tile
#print axioms WilsonPublicCheck.Charge.packet_sum
#print axioms WilsonPublicCheck.Charge.cost
#print axioms WilsonPublicCheck.Charge.norm_tile
#print axioms WilsonPublicCheck.Charge.norm_field
#print axioms WilsonPublicCheck.Charge.norm_charge
