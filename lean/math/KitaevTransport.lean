import math.KitaevFlow
import math.KitaevRelativeBound
import math.KitaevVacua

/-!
# Transport of the Hamiltonian and stability of the gap

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Picard`, `Transport`, `Stretch`, `Stability`, `SpectralBlocks`, `Invariance`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### A global solution of a bounded linear evolution by the Picard series -/

namespace Ordered
variable {A : Type*} [CStarAlgebra A] {F : ℝ → A} {M : ℝ}

def term (F : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 1
  | n+1 => fun t => ∫ u in (0:ℝ)..t, F u * term F n u

def derivTerm (F : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 0
  | n+1 => fun t => F t * term F n t

theorem term_deriv (h : Continuous F) (n : ℕ) (t : ℝ) :
    HasDerivAt (term F n) (derivTerm F n t) t := by
  induction n generalizing t with
  | zero => exact hasDerivAt_const t _
  | succ n ih =>
    have c : Continuous fun u => F u * term F n u :=
      h.mul (continuous_iff_continuousAt.mpr fun u => (ih u).continuousAt)
    exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem major_deriv (M : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (M*s)^(n+1) / (n+1).factorial)
      (M*((M*t)^n/n.factorial)) t := by
  convert (((hasDerivAt_id' t).const_mul M).pow (n+1)).div_const
    ((n+1).factorial:ℝ) using 1 <;> try rfl
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel,mul_one]
  field_simp

theorem term_bound (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (n : ℕ) (t : ℝ) :
    ‖term F n t‖ ≤ (M*|t|)^n / n.factorial := by
  induction n generalizing t with
  | zero => simpa [term] using unit_norm (x := (1:A)) (by simp)
  | succ n ih =>
    have nn := (norm_nonneg _).trans (b 0)
    have v (a : ℝ) (ha : |a|=1) (u : ℝ) (hu : 0 ≤ u) :
        ‖term F (n+1) (a*u)‖ ≤ (M*u)^(n+1) / (n+1).factorial := by
      let g (r : ℝ) := term F (n+1) (a*r)
      let d (r : ℝ) := a • (F (a*r) * term F n (a*r))
      have dg (r : ℝ) : HasDerivAt g (d r) r := by
        simpa only [mul_one,derivTerm] using!
          (term_deriv h (n+1) (a*r)).scomp r ((hasDerivAt_id' r).const_mul a)
      have w (r : ℝ) (hr : r ∈ Ico 0 u) :
          ‖d r‖ ≤ M*((M*r)^n/n.factorial) := by
        dsimp only [d]
        rw [norm_smul,Real.norm_eq_abs,ha,one_mul]
        apply (norm_mul_le ..).trans
        have k := ih (a*r)
        rw [abs_mul,ha,one_mul,abs_of_nonneg hr.1] at k
        exact mul_le_mul (b _) k (norm_nonneg _) nn
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := g) (f' := d) (B := fun s : ℝ => (M*s)^(n+1) / (n+1).factorial)
        (B' := fun s => M*((M*s)^n/n.factorial))
        (fun s _ => (dg s).continuousAt.continuousWithinAt)
        (fun s _ => (dg s).hasDerivWithinAt) (by simp [g,term]) (major_deriv M n) w
        (right_mem_Icc.mpr hu)
    rcases le_total 0 t with ht|ht
    · simpa [abs_of_nonneg ht] using v 1 (by simp) t ht
    · simpa [abs_of_nonpos ht] using v (-1) (by simp) (-t) (by linarith)

def solve (F : ℝ → A) (t : ℝ) := ∑' n, term F n t

theorem terms (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (t : ℝ) :
    Summable fun n => term F n t :=
  .of_norm_bounded (Real.summable_pow_div_factorial _) (fun n => term_bound h b n t)

theorem solve_zero (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) : solve F 0 = 1 := by
  rw [solve,(terms h b _).tsum_eq_zero_add]
  simp [term]

theorem solve_deriv (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (t : ℝ) :
    HasDerivAt (solve F) (F t * solve F t) t := by
  let L := |t|+1
  have tl : |t| < L := by dsimp [L];linarith
  let z (n : ℕ) : ℝ := M*((M*L)^n/n.factorial)
  let u (n : ℕ) := if n=0 then 0 else z (n-1)
  have sm : Summable u := by
    apply (summable_nat_add_iff 1).mp
    simpa [u,z] using (Real.summable_pow_div_factorial (M*L)).mul_left M
  have d (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (-L) L) : ‖derivTerm F n s‖ ≤ u n := by
    have v : |s| ≤ L := (abs_lt.mpr hs).le
    have w := (norm_nonneg _).trans (b 0)
    cases n with
    | zero => simp [u,derivTerm]
    | succ n =>
      simp only [derivTerm,u,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,z]
      exact (norm_mul_le ..).trans (mul_le_mul (b _) ((term_bound h b _ _).trans
        (by gcongr)) (norm_nonneg _) w)
  have ht := abs_lt.mp tl
  have v := hasDerivAt_tsum_of_isPreconnected sm isOpen_Ioo isPreconnected_Ioo
    (g := term F) (g' := derivTerm F)
    (fun n u _ => term_deriv h n u) d (show t ∈ Ioo (-L) L from ht) (terms h b t) ht
  have k : Summable (fun n => derivTerm F n t) := .of_norm_bounded sm (fun n => d n _ ht)
  rw [k.tsum_eq_zero_add,derivTerm,zero_add] at v
  simp only [derivTerm,(terms h b t).tsum_mul_left] at v
  exact v

theorem solve_fixed (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (φ : A ≃⋆ₐ[ℂ] A)
    (k : ∀ t, φ (F t) = F t) (t : ℝ) : φ (solve F t) = solve F t := by
  have eq (n : ℕ) (u : ℝ) : φ (term F n u) = term F n u := by
    induction n generalizing u with
    | zero => exact map_one φ
    | succ n ih =>
      have c : Continuous fun r => F r * term F n r :=
        h.mul (continuous_iff_continuousAt.mpr fun r => (term_deriv h n r).continuousAt)
      have a := ((autoL φ).intervalIntegral_comp_comm (μ := volume) (c.intervalIntegrable 0 u)).symm
      change φ (∫ r in (0:ℝ)..u, F r * term F n r) = ∫ r in (0:ℝ)..u, φ (F r * term F n r) at a
      simp only [map_mul,k,ih] at a
      exact a
  have a := (autoL φ).map_tsum (terms h b t)
  change φ (solve F t) = ∑' n, φ (term F n t) at a
  simpa only [eq] using! a

end Ordered

section FromSolution
variable {A : Type*} [CStarAlgebra A] {K U : ℝ → A}

theorem constant_of_zero {f : ℝ → A} (h : ∀ t, HasDerivAt f 0 t) (s : ℝ) :
    f s = f 0 :=
  is_const_of_deriv_eq_zero (fun _ => (h _).differentiableAt) (fun _ => (h _).deriv) s 0

theorem Evolution.of_deriv [IsDedekindFiniteMonoid A] (init : U 0 = 1)
    (sa : ∀ t, IsSelfAdjoint (K t))
    (d : ∀ t, HasDerivAt U (Complex.I • (K t * U t)) t) : Evolution K U := by
  have e (t : ℝ) : HasDerivAt (fun u => star (U u)*U u) 0 t := by
    have v := (d t).star.mul (d t)
    simpa only [star_smul,star_mul,(sa t).star_eq,Complex.star_def,Complex.conj_I,neg_smul,
      neg_mul,smul_mul_assoc,mul_smul_comm,mul_assoc,neg_add_cancel] using! v
  refine ⟨init,sa,fun t => ?_,d⟩
  have b := constant_of_zero e t
  rw [init,star_one,one_mul] at b
  exact ⟨b,mul_eq_one_symm b⟩

theorem Evolution.conserved (e : Evolution K U) {x : A} (h : ∀ t, Commute x (K t)) (s : ℝ) :
    Commute x (U s) := by
  have a (t : ℝ) : HasDerivAt (fun u => adj (U u) x) 0 t := by
    simpa only [br_eq (h t),adj_zero,smul_zero] using e.deriv_adj x t
  have b := constant_of_zero a s
  rw [e.init,adj_id] at b
  have c := congrArg (U s * ·) b
  rw [adj,← mul_assoc, ← mul_assoc, (e.unit s).2,one_mul] at c
  exact c

end FromSolution


end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### The transported Hamiltonian and supercharge -/

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

def skew (N : ℕ) [NeZero N] (s : ℝ) := Complex.I • generator N s
def U (N : ℕ) [NeZero N] := Ordered.solve (skew N)
def moved (N : ℕ) [NeZero N] (s : ℝ) := adj (U N s) (H N s)
def odd (N : ℕ) [NeZero N] (s : ℝ) := adj (U N s) (R N s)
def tangent (N : ℕ) [NeZero N] (s : ℝ) := adj (U N s) (totalV N)

theorem skew_cont (hN : 2 < N) : Continuous (skew N) :=
  (continuous_const (y := Complex.I)).smul (generator_cont hN)

theorem skew_bound (hN : 2 < N) (s : ℝ) :
    ‖skew N s‖ ≤ ‖totalV N‖ * timeScale * 64 := by
  rw [skew,norm_smul,Complex.norm_I,one_mul]
  exact drive_norm (Hself hN _) _

theorem path (hN : 2 < N) : Evolution (generator N) (U N) := by
  apply Evolution.of_deriv (Ordered.solve_zero (skew_cont hN) (skew_bound hN)) (generator_sa hN)
  intro s
  rw [← smul_mul_assoc]
  exact Ordered.solve_deriv (skew_cont hN) (skew_bound hN) _

theorem tU (hN : 2 < N) (s : ℝ) (j : ℤ) : (shift N).t j (U N s) = U N s :=
  Ordered.solve_fixed (skew_cont hN) (skew_bound hN) ((shift N).t j)
    (fun u => by rw [skew,map_smul,generator_t hN]) _

theorem PiU (hN : 2 < N) (s : ℝ) : Commute (parityOp N) (U N s) :=
  (path hN).conserved (generator_even hN) _

theorem translate_adj (hN : 2 < N) (s : ℝ) (x : Register N) :
    (shift N).S (adj (U N s) x) = adj (U N s) ((shift N).S x) := by
  rw [adj,Shift.S_mul _ _ _ (tU hN s),Shift.mul_S _ _ _ (by intro i; rw [map_star,tU hN])]
  rfl

theorem moved_deriv (hN : 2 < N) (s : ℝ) :
    HasDerivAt (moved N) (low (moved N s) (tangent N s) + (s*N) • (1:Register N)) s := by
  have e := path hN
  have a := e.derivative (H_deriv s)
  rw [add_right_comm, generator,drive_identity (Hself hN _), adj_add, low_adj (Hself hN _) (e.unit _),
    adj_smul, adj_fixed (e.unit _) (Commute.one_left _)] at a
  exact a

theorem moved_sq (hN : 2 < N) (s : ℝ) :
    moved N s = (1/2:ℝ) • (odd N s * odd N s) := by
  rw [moved,← square hN,adj_smul,adj_mul ((path hN).unit _)]
  rfl

theorem moved_init (hN : 2 < N) : moved N 0 = H N 0 := by rw [moved,(path hN).init,adj_id]

theorem moved_sa (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (moved N s) :=
  adj_sa _ (Hself hN _)

theorem odd_sa (hN : 2 < N) (s : ℝ) : star (odd N s) = odd N s := by
  rw [odd,adj_star,Rself hN]

theorem moved_pos (hN : 2 < N) (s : ℝ) : 0 ≤ moved N s := by
  rw [moved_sq hN]
  exact smul_nonneg (by norm_num) (by simpa only [odd_sa hN] using star_mul_self_nonneg (odd N s))

theorem moved_cont (hN : 2 < N) : Continuous (moved N) :=
  continuous_iff_continuousAt.mpr fun s => (moved_deriv hN s).continuousAt

theorem odd_comm (hN : 2 < N) (s : ℝ) : Commute (odd N s) (moved N s) := by
  rw [moved_sq hN]
  exact ((Commute.refl _).mul_right (Commute.refl _)).smul_right _

theorem odd_parity (hN : 2 < N) (s : ℝ) :
    odd N s * parityOp N = -(parityOp N * odd N s) := by
  have a := congrArg (adj (U N s)) (PiR (N := N) s)
  have b : ∀ x, adj (U N s) (-x) = -adj (U N s) x := by intro x; simp [adj]
  rw [b,adj_mul ((path hN).unit _),adj_mul ((path hN).unit _),
    adj_fixed ((path hN).unit _) (PiU hN _)] at a
  exact a

/-- Uniform growth bound for the weighted norm along the parameter path. -/
def expansion : ℝ := 3^25

theorem exp_budget {s : ℝ} (hv : speed*s ≤ 25) : Real.exp (speed*s) ≤ expansion := by
  apply (Real.exp_le_exp.mpr hv).trans
  rw [show (25:ℝ)=(↑(25:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 25

theorem transported (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hv : speed*s ≤ 25)
    {x : Register N} (hx : weight.Has x 4) :
    weight.Has (adj (U N s) x) (4*expansion) := by
  have t := propagate_adjoint speed_pos.le (path hN)
    (fun _ ht => generator_rate hN ⟨ht.1,ht.2.trans hs.2⟩) hx hs.1
  exact t.mono (by linarith [exp_budget hv])

theorem moved_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hv : speed*s ≤ 25)
    {x : Register N} (hx : Off 0 2 x) (nx : ‖x‖ ≤ 2) (m : ℕ) :
    tail m (adj (U N s) x) ≤ (4*expansion)/weight.w (m+1) := by
  rw [le_div_iff₀ (weight.pos _)]
  have a := (Weight.of_off weight hx nx).mono
    (show 2*weight.w 2 ≤ 4 by norm_num [weight,scale,reach])
  exact (transported hN hs hv a).2 m

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band


namespace JW
open Taper
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Differentiating the transported Hamiltonian with a scalar factor -/

def extent : ℕ := 393216
def gain : ℝ := 65536
def stretch (s : ℝ) := 1 + gain*s
def sample (s : ℝ) := 2*s + gain⁻¹
def offset (s : ℝ) := s/(2*gain)+s^2/2+gain*s^3/6

lemma gain_pos : 0 < gain := by norm_num [gain]
lemma extent_big : 2 ≤ extent := by decide

def inputH (N : ℕ) [NeZero N] (s : ℝ) := localH N (sample s) extent
def portion (N : ℕ) [NeZero N] (s : ℝ) :=
  gain • adj (U N s) (low (H N s) (inputH N s))
def increment (N : ℕ) [NeZero N] (s : ℝ) := ∫ t in (0:ℝ)..s, portion N t

theorem input_sa (hN : extent < N) (s : ℝ) : IsSelfAdjoint (inputH N s) :=
  local_sa (by have := extent_big;omega) hN _

theorem portion_sa (hN : extent < N) (s : ℝ) : IsSelfAdjoint (portion N s) :=
  (IsSelfAdjoint.all _).smul (adj_sa _ (low_sa (Hself (by have := extent_big;omega) _) (input_sa hN _)))

theorem portion_cont (hN : 2 < N) : Continuous (portion N) := by
  have z : Continuous (inputH N) := (local_cont (show 1 < N by omega) extent).comp
    (by unfold sample;fun_prop : Continuous sample)
  have a := (path hN).cont
  exact (continuous_const (y:=gain)).smul
    ((a.star.mul (low_joint continuous_H (Hself hN) z)).mul a)

theorem increment_sa (hN : extent < N) (s : ℝ) : IsSelfAdjoint (increment N s) := by
  have k : 2 < N := by have := extent_big;omega
  have e := involL.intervalIntegral_comp_comm ((portion_cont k).intervalIntegrable 0 s (μ:=volume))
  change involL _ = _
  apply e.symm.trans
  exact intervalIntegral.integral_congr fun t _ => (portion_sa hN t).star_eq

theorem displaced (N : ℕ) [NeZero N] (s : ℝ) :
    H N (sample s) = H N s + (s+gain⁻¹) • totalV N +
      (((sample s)^2-s^2)/2*N) • (1:Register N) := by
  rw [H_form,H_form s,sample]
  module

theorem transported_sample (hN : 2 < N) (s : ℝ) :
    adj (U N s) (H N (sample s)) = moved N s + (s+gain⁻¹) • tangent N s +
      (((sample s)^2-s^2)/2*N) • (1:Register N) := by
  rw [displaced,adj_add,adj_add,adj_smul,adj_smul,adj_fixed ((path hN).unit s) (Commute.one_left _)]
  rfl

theorem portion_sum (hN : 2 < N) (s : ℝ) :
    (shift N).S (portion N s) = gain • moved N s +
      stretch s • (low (moved N s) (tangent N s) + (s*N) • (1:Register N)) +
      ((stretch s^2/(2*gain))*N) • (1:Register N) := by
  rw [portion,Shift.S_real,translate_adj hN,low_translate _ (Hself hN _) (fun _ => Shift.t_S ..),
    inputH,local_total extent_big,low_adj (Hself hN _) ((path hN).unit _),transported_sample hN]
  let L := lowL (moved_sa hN s)
  have hh : L (moved N s) = moved N s := low_fixed (moved_sa hN _) (Commute.refl _)
  have ht : L 1 = 1 := low_fixed (moved_sa hN _) (Commute.one_left _)
  change gain • L _ = _
  rw [map_add,map_add,map_smul,map_smul,hh,ht]
  have a : gain*(s+gain⁻¹) = stretch s := by unfold stretch gain;ring
  have b : gain*(((sample s)^2-s^2)/2*N) = stretch s*(s*N)+(stretch s^2/(2*gain))*N := by
    unfold sample stretch gain;ring
  rw [smul_add,smul_add,smul_smul,smul_smul,a,b,add_smul]
  change _ = gain • moved N s + stretch s • (L (tangent N s) + _) + _
  rw [smul_add (stretch s),smul_smul]
  abel

theorem stretch_deriv (s : ℝ) : HasDerivAt stretch gain s := by
  unfold stretch
  exact (by simpa only [mul_one] using (((hasDerivAt_id' s).const_mul gain).const_add (1:ℝ)))

theorem offset_deriv (s : ℝ) : HasDerivAt offset (stretch s^2/(2*gain)) s := by
  unfold offset stretch gain
  have a := (hasDerivAt_id' s)
  convert ((a.div_const (2*65536:ℝ)).add ((a.pow 2).div_const (2:ℝ))).add
    (((a.pow 3).const_mul (65536:ℝ)).div_const (6:ℝ)) using 1 <;> first | rfl | norm_num;ring

theorem increment_sum (hN : 2 < N) (s : ℝ) :
    (shift N).S (increment N s) =
      stretch s • moved N s + (offset s*N) • (1:Register N) - H N 0 := by
  let F := fun t => stretch t • moved N t + (offset t*N) • (1:Register N)
  let d := fun t => (shift N).sumL (portion N t)
  have f (u : ℝ) : HasDerivAt F (d u) u := by
    change HasDerivAt F ((shift N).S (portion N u)) u
    rw [portion_sum hN,add_comm (gain • moved N u)]
    exact ((stretch_deriv u).smul (moved_deriv hN u)).add
      (((offset_deriv u).mul_const (N:ℝ)).smul_const (1:Register N))
  have c : Continuous d := (shift N).sumL.continuous.comp (portion_cont hN)
  change (shift N).sumL (increment N _) = _
  rw [increment,← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((portion_cont hN).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => f u) (c.intervalIntegrable _ _)]
  simp [F,moved_init hN,stretch,offset]

def errorSite (N : ℕ) [NeZero N] (s c : ℝ) :=
  (stretch s*c/N + offset s) • (1 : Register N) - increment N s

theorem sum_errorSite (hN : 2 < N) (s c : ℝ) :
    (shift N).S (errorSite N s c) = H N 0 - stretch s • (moved N s - c • (1 : Register N)) := by
  rw [errorSite,Shift.S_sub,increment_sum hN,Shift.S_real,Shift.S_one,smul_smul,add_mul,
    div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  module

theorem errorSite_sa (hN : extent < N) (s c : ℝ) : IsSelfAdjoint (errorSite N s c) :=
  ((IsSelfAdjoint.all _).smul (star_one _)).sub (increment_sa hN s)

theorem sample_mem (hs : s ∈ Icc 0 (1/10000)) : sample s ∈ Icc 0 (1/96) := by
  have a := hs.1
  have b := hs.2
  unfold sample gain
  constructor <;> linarith

theorem small_source (hN : extent < N) (hs : s ∈ Icc 0 (1/10000)) :
    (-(gain*5/(((extent:ℝ)+1)^2-4))) • (1:Register N) ≤ portion N s := by
  have k : 2 < N := by have := extent_big;omega
  have a := low_lower k (local_lower k extent_big hN (sample_mem hs)) s
  have e := star_left_conjugate_le_conjugate a (U N s)
  change adj (U N s) _ ≤ adj (U N s) _ at e
  rw [adj_smul,adj_fixed ((path k).unit _) (Commute.one_left _)] at e
  have t := smul_le_smul_of_nonneg_left e gain_pos.le
  rw [smul_smul,mul_neg,← mul_div_assoc] at t
  exact t

theorem increment_lower (hN : extent < N) (hs : s ∈ Icc 0 (1/10000)) :
    (-(gain*5/(((extent:ℝ)+1)^2-4))*s) • (1:Register N) ≤ increment N s := by
  have k : 2 < N := by have := extent_big;omega
  let b := (-(gain*5/(((extent:ℝ)+1)^2-4))) • (1:Register N)
  have t : (∫ _ in (0:ℝ)..s, b) ≤ increment N s := by
    rw [increment,intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1]
    exact setIntegral_mono_on (continuous_const.integrableOn_Ioc ..)
      ((portion_cont k).integrableOn_Ioc ..) measurableSet_Ioc (fun t ht => small_source hN ⟨ht.1.le,ht.2.trans hs.2⟩)
  rw [intervalIntegral.integral_const,sub_zero] at t
  dsimp only [b] at t
  rw [smul_smul,mul_comm s] at t
  exact t

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band
namespace JW
open Taper
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Small changes of parameter and the relative estimate on the transported Hamiltonian -/

/-- Extend the path past the parameter for ε = 10⁻⁶ to prove a strict inequality. -/
def stepSize : ℝ := 2/(10^6 - 3)
def cost : ℝ := 23/10^12
def radius : ℕ := 80000000

theorem radius_big : 65536 ≤ radius := by decide
theorem step_pos : 0 < stepSize := by norm_num [stepSize]
theorem step_le : stepSize ≤ 1 := by norm_num [stepSize]
theorem cost_pos : 0 < cost := by unfold cost;positivity

theorem short (hs : s ∈ Icc 0 stepSize) : s ∈ Icc 0 1 := ⟨hs.1,hs.2.trans step_le⟩

theorem narrow (hs : s ∈ Icc 0 stepSize) : s ∈ Icc 0 (1/96) :=
  ⟨hs.1,hs.2.trans (by norm_num [stepSize])⟩

theorem short_speed (hs : s ∈ Icc 0 stepSize) : speed*s ≤ 25 := by
  apply (mul_le_mul_of_nonneg_left hs.2 speed_pos.le).trans
  norm_num [speed,timeScale,stepSize]

theorem norm_proj {A : Type*} [CStarAlgebra A] {p : A} (hp : IsStarProjection p)
    (hn : p ≠ 0) : ‖p‖ = 1 := by
  have e := norm_mul_le p p
  rw [pm hp] at e
  exact (pn hp).antisymm (by nlinarith [norm_pos_iff.mpr hn])

theorem P_ne : P N ≠ 0 := by
  intro h
  have e := congrArg (· * (p N).vac) h
  rw [P,add_mul,tqp,zero_add,pm (p N).vP_all,zero_mul] at e
  exact pne e

theorem short_sample (hs : s ∈ Icc 0 stepSize) : s ∈ Icc 0 (1/10000) :=
  ⟨hs.1,hs.2.trans (by norm_num [stepSize])⟩

theorem size_ok (hN : 1073741824 ≤ N) : extent < N := by unfold extent;omega

def flowBudget : ℝ := gain * (48 * weight.w extent * expansion)

theorem flow_pos : 0 < flowBudget := by
  have := gain_pos
  have := weight.pos extent
  unfold flowBudget expansion
  positivity

theorem increment_tail (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (m : ℕ) :
    tail m (increment N s) ≤ flowBudget/weight.w (m+1)*s := by
  have e (t : ℝ) (ht : t ∈ Ι 0 s) : tail m (portion N t) ≤ flowBudget/weight.w (m+1) := by
    rw [uIoc_of_le hs.1] at ht
    rw [le_div_iff₀ (weight.pos _)]
    have a : t ∈ Icc 0 stepSize := ⟨ht.1.le,ht.2.trans hs.2⟩
    have b := weight_local hN (narrow a) extent_big (sample_mem (short_sample a))
    have z := propagate_adjoint speed_pos.le (path hN)
      (fun _ hy => generator_rate hN ⟨hy.1,hy.2.trans (narrow a).2⟩) b a.1
    have d := z.mono (mul_le_mul_of_nonneg_left (exp_budget (short_speed a))
      (mul_nonneg (by norm_num) (weight.pos _).le))
    exact (d.scale_by gain_pos.le).2 _
  simpa only [increment,sub_zero,abs_of_nonneg hs.1] using
    tail_interval m ((portion_cont hN).intervalIntegrable 0 s) e

theorem stretch_pos (hs : 0 ≤ s) : 0 < stretch s := by
  have := gain_pos
  unfold stretch;positivity

theorem stretch_le (hs : s ∈ Icc 0 stepSize) : stretch s ≤ stretch stepSize :=
  add_le_add_right (mul_le_mul_of_nonneg_left hs.2 gain_pos.le) _

theorem offset_le (hs : s ∈ Icc 0 stepSize) : offset s ≤ offset stepSize := by
  have a := hs.1
  have b := gain_pos
  unfold offset
  gcongr <;> exact hs.2

theorem errorSite_le (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) {c : ℝ}
    (a : |c| ≤ gap/2) : errorSite N s c ≤ cost • (1:Register N) := by
  have nc : (1073741824:ℝ) ≤ N := by exact_mod_cast hN
  have v := increment_lower (size_ok hN) (short_sample hs)
  rw [errorSite]
  apply (sub_le_sub le_rfl v).trans
  rw [← sub_smul]
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  have k : stretch s*c/N ≤ stretch stepSize*(gap/2)/1073741824 := by
    have := gap_pos
    have u := (stretch_pos hs.1).le
    have z := (stretch_pos step_pos.le).le
    have y := (mul_le_mul_of_nonneg_left ((le_abs_self c).trans a) u).trans
      (mul_le_mul_of_nonneg_right (stretch_le hs) (by positivity))
    apply (div_le_div_of_nonneg_right y (by positivity : 0 ≤ (N:ℝ))).trans
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) nc
  have p : 0 ≤ gain*5/(((extent:ℝ)+1)^2-4) := by norm_num [gain,extent]
  rw [neg_mul,sub_neg_eq_add]
  apply (add_le_add (add_le_add k (offset_le hs)) (mul_le_mul_of_nonneg_left hs.2 p)).trans
  norm_num [gap,stepSize,stretch,offset,extent,gain,cost]

theorem reciprocal_weight {m : ℕ} (hm : 1 ≤ m) :
    (4*expansion)/weight.w (m-1+1) ≤ (4*expansion)*scale^14/(m:ℝ)^14 := by
  have := scale_pos
  have hh : 0 ≤ expansion := by unfold expansion;positivity
  rw [Nat.sub_add_cancel hm]
  change ((4*expansion):ℝ)/(1+(m:ℝ)/scale)^14 ≤ _
  calc
    _ ≤ (4*expansion)/((m:ℝ)/scale)^14 := by gcongr;linarith
    _ = _ := by rw [div_pow,div_div_eq_mul_div]

theorem eighth_moment {m : ℕ} (hm : radius ≤ m) :
    ((m:ℝ)/radius)^8 * weight.w radius ≤ weight.w m := by
  let u := (m:ℝ)/radius-1
  have r : (0:ℝ) < radius := by norm_num [radius]
  have hu : 0 ≤ u := sub_nonneg.mpr ((one_le_div r).mpr (by exact_mod_cast hm))
  have q : (1+u)^4 ≤ (1+4/7*u)^7 := by
    rw [← sub_nonneg]
    ring_nf
    positivity
  have b : (1+u)^8 ≤ (1+4/7*u)^14 := by
    rw [show (8:ℕ)=4*2 by decide,show (14:ℕ)=7*2 by decide,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) q _
  have t : 1+u=(m:ℝ)/radius := by unfold u;ring
  rw [t] at b
  apply (mul_le_mul_of_nonneg_right b (weight.pos radius).le).trans
  change _ * (1+(radius:ℝ)/scale)^14 ≤ (1+(m:ℝ)/scale)^14
  rw [← mul_pow]
  have := scale_pos
  apply pow_le_pow_left₀ (by positivity)
  have a : (radius:ℝ) ≤ m := by exact_mod_cast hm
  norm_num [u,scale,reach,radius] at a ⊢
  linarith [show (80000000:ℝ) ≤ m by exact_mod_cast a]

theorem tail_budget {m : ℕ} (hm : radius ≤ m) (hs : s ∈ Icc 0 stepSize) :
    flowBudget/weight.w (m-1+1)*s ≤ cost*(radius:ℝ)^8/512/(m:ℝ)^8 := by
  have rn := radius_big
  have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have r : (0:ℝ) < radius := by norm_num [radius]
  have k := weight.pos radius
  have h := (weight.pos m)
  have d : (flowBudget:ℝ) * stepSize ≤ cost/512 * weight.w radius := by
    norm_num [stepSize,cost,weight,scale,reach,radius,flowBudget,expansion,gain,extent]
  rw [Nat.sub_add_cancel (by omega),div_mul_eq_mul_div,div_le_iff₀ h]
  apply (mul_le_mul_of_nonneg_left hs.2 flow_pos.le).trans
  apply d.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (eighth_moment hm) (by have := cost_pos; positivity))
  field_simp
  exact le_rfl

theorem errorSite_trunc (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) (c : ℝ) :
    (system (show 1 < N by omega)).Trunc (errorSite N s c) radius
      (cost*(radius:ℝ)^8/512) := by
  intro m hm
  have rn := radius_big
  obtain ⟨y,hy,sy,dy⟩ := self_closest (increment_sa (size_ok hN) s) (m-1)
  refine ⟨(stretch s*c/N+offset s) • (1:Register N) - y,
    ((IsSelfAdjoint.all _).smul (star_one _)).sub sy,?_,?_⟩
  · exact (System.Near.one.real _).sub (hy.near _ (by omega))
  · rw [errorSite,sub_sub_sub_cancel_left,norm_sub_rev]
    exact dy.trans ((increment_tail (by omega) hs (m-1)).trans (tail_budget hm hs))

/-- A pointwise vacuum cancellation bounds the transported Hamiltonian
relative to the unperturbed one, leaving a uniform gap above the doublet. -/
theorem upgraded (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) {c : ℝ}
    (z : errorSite N s c * P N = 0) (a : |c| ≤ gap/2) :
    (23/2*gap) • (1-P N) ≤ moved N s - c • (1:Register N) := by
  have h : 2 < N := by omega
  let S := system (show 1 < N by omega)
  let fee := 128*(radius:ℝ)*cost
  have k : H N 0 - stretch s • (moved N s - c • (1:Register N)) ≤ fee • H N 0 := by
    have ref : (shift N).S (S.h0 0) * S.groundP = 0 := by
      rw [show (shift N).S (S.h0 0)=H N 0 from (H_0 (show 1 < N by omega)).symm]
      exact annihilate h
    have v := S.pointwise (by omega) ref cost_pos.le radius_big (errorSite_sa (size_ok hN) s c) z
      (errorSite_le hN hs a) (errorSite_trunc hN hs c)
    rw [sum_errorSite h,show (shift N).S (S.h0 0)=H N 0 from (H_0 (show 1 < N by omega)).symm] at v
    exact v
  apply le_of_smul_le_smul_left _ (stretch_pos hs.1)
  rw [smul_smul]
  apply le_trans _ (sub_le_comm.mp k)
  have v := smul_le_smul_of_nonneg_left (reference_long (N:=N) (by omega))
    (show 0 ≤ 1-fee by norm_num [fee,radius,cost])
  rw [smul_smul,sub_smul,one_smul] at v
  have g : stretch s*(23/2*gap) ≤ (1-fee)*(1/30) := by
    have := gap_pos
    apply (mul_le_mul_of_nonneg_right (stretch_le hs) (by positivity : 0 ≤ 23/2*gap)).trans
    norm_num [stretch,stepSize,gain,gap,fee,radius,cost]
  exact (smul_le_smul_of_nonneg_right g
    (proj (show 1 < N by omega)).one_sub.nonneg).trans v

end JW




end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Spectral matrix elements and the cutoff -/

section Elements
variable {A : Type*} [CStarAlgebra A] {E l r : A} {a b : ℝ}

def element (l r : A) : A →L[ℝ] A where
  toFun x := l*x*r
  map_add' := by intro x y;rw [mul_add,add_mul]
  map_smul' := by intro c x;rw [mul_smul_comm,smul_mul_assoc];rfl
  cont := by fun_prop

theorem element_deriv (h : IsSelfAdjoint E) (u : l*E=a • l) (v : E*r=b • r)
    (x : A) (t : ℝ) :
    HasDerivAt (fun z => l*evolve E z x*r)
      ((↑(a-b)*Complex.I) • (l*evolve E t x*r)) t := by
  have q (y : A) : l*br E y*r = (a-b) • (l*y*r) := by
    rw [br,mul_sub,sub_mul,← mul_assoc,u,smul_mul_assoc,smul_mul_assoc,
      mul_assoc l (y*E),mul_assoc y E,v,mul_smul_comm,mul_smul_comm,sub_smul,mul_assoc]
  have e := ((evolve_deriv h x t).const_mul l).mul_const r
  rw [mul_smul_comm,smul_mul_assoc,q,← Complex.coe_smul,smul_smul,mul_comm Complex.I] at e
  exact e

theorem element_evolve (h : IsSelfAdjoint E) (u : l*E=a • l) (v : E*r=b • r)
    (x : A) (t : ℝ) :
    l*evolve E t x*r = Complex.exp (↑((a-b)*t)*Complex.I) • (l*x*r) := by
  let z (t : ℝ) := ↑((a-b)*t)*Complex.I
  have d (t : ℝ) : HasDerivAt z (↑(a-b)*Complex.I) t := by
    simpa [z] using! (((hasDerivAt_id' t).const_mul (a-b)).ofReal_comp.mul_const Complex.I)
  have k (t : ℝ) : HasDerivAt (fun s => Complex.exp (-z s) • (l*evolve E s x*r)) 0 t := by
    have e := (d t).neg.cexp.smul (element_deriv h u v x t)
    simpa only [smul_smul,mul_neg,neg_smul,add_neg_cancel,Pi.neg_apply] using! e
  have e := congrArg (Complex.exp (z t) • ·) (constant_of_zero k t)
  rw [smul_smul, ← Complex.exp_add, add_neg_cancel,Complex.exp_zero,one_smul,
    show z 0 = 0 by simp [z],neg_zero,Complex.exp_zero,one_smul,evolve_zero] at e
  exact e

theorem element_low (h : IsSelfAdjoint E) (u : l*E=a • l) (v : E*r=b • r)
    (s : 10*gap ≤ |a-b|) (x : A) : l*low E x*r = 0 := by
  have w (t : ℝ) : l*(f t • evolve E (timeScale*t) x)*r =
      (f t • Complex.exp (↑(timeScale*t*(a-b))*Complex.I)) • (l*x*r) := by
    rw [mul_smul_comm,smul_mul_assoc,element_evolve h u v, mul_comm (a-b), smul_assoc]
  have e := ((element l r).integral_comp_comm (low_int h x)).symm
  change l*low E x*r = ∫ t, l*(f t • evolve E (timeScale*t) x)*r at e
  simp_rw [w] at e
  rw [integral_smul_const,zero_mean s,zero_smul] at e
  exact e

end Elements

section Resolve
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem resolve {E : Mat ι} (h : IsSelfAdjoint E) :
    ∃ (p : ι → Mat ι) (a : ι → ℝ), (∑ i, p i) = 1 ∧
      (∀ i, p i*E = (a i) • p i) ∧ (∀ i, E*p i = (a i) • p i) := by
  classical
  have e : E.IsHermitian := h
  let φ := Unitary.conjStarAlgAut ℂ (Mat ι) e.eigenvectorUnitary
  let a := e.eigenvalues
  let v (i j : ι) : ℂ := if j=i then 1 else 0
  let z : ι → ℂ := fun j => a j
  have hz : E = φ (diagonal z) := e.spectral_theorem
  have p : ∑ i, diagonal (v i) = (1 : Mat ι) := by
    ext i j
    by_cases r : i=j
    · subst j; simp [Matrix.sum_apply,v]
    · simp [Matrix.sum_apply,r]
  have eq (i : ι) : diagonal (v i) * diagonal z = (↑(a i):ℂ) • diagonal (v i) := by
    rw [diagonal_mul_diagonal,← diagonal_smul]
    congr 1
    funext j
    by_cases h : j=i <;> simp [v,h,z]
  refine ⟨fun i => φ (diagonal (v i)),a,?_,?_,?_⟩
  · rw [← map_sum,p,map_one]
  · intro i
    rw [hz,← map_mul,eq,map_smul,Complex.coe_smul]
  · intro i
    have b : diagonal z * diagonal (v i) = diagonal (v i) * diagonal z := by
      rw [diagonal_mul_diagonal,diagonal_mul_diagonal];congr 1;funext;ring
    rw [hz,← map_mul,b,eq,map_smul,Complex.coe_smul]

end Resolve

section Splitting
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

structure Separated (p E : A) : Prop where
  small : p*E*p ≤ gap • p
  large : (11*gap) • (1-p) ≤ (1-p)*E*(1-p)

variable {p E l r : A} {a b : ℝ}

theorem left_bound (hp : IsStarProjection p) (v : Separated p E)
    (h : l*E = a • l) (k : l*p=l) (e : l ≠ 0) : a ≤ gap := by
  have w : 0 < l * star l := lt_of_le_of_ne (mul_star_self_nonneg _) (by
    intro c;exact e ((CStarRing.mul_star_self_eq_zero_iff _).mp c.symm))
  have b : p * star l = star l := by simpa only [star_mul,ps hp] using congrArg star k
  have z := star_right_conjugate_le_conjugate v.small l
  rw [← mul_assoc, ← mul_assoc,k,mul_assoc _ p (star l),b,h,smul_mul_assoc,
    mul_smul_comm,k,smul_mul_assoc] at z
  exact (smul_le_smul_iff_of_pos_right w).mp z

theorem right_bound (hp : IsStarProjection p) (v : Separated p E)
    (h : E*r = b • r) (k : (1-p)*r=r) (e : r ≠ 0) : 11*gap ≤ b := by
  have w : 0 < star r * r := lt_of_le_of_ne (star_mul_self_nonneg _) (by
    intro c;exact e ((CStarRing.star_mul_self_eq_zero_iff _).mp c.symm))
  have a : star r * (1-p) = star r := by
    simpa only [star_mul,ps hp.one_sub] using congrArg star k
  have z := star_left_conjugate_le_conjugate v.large r
  rw [mul_smul_comm,a,smul_mul_assoc, ← mul_assoc, ← mul_assoc,a,mul_assoc _ (1-p) r,k,
    mul_assoc,h,mul_smul_comm] at z
  exact (smul_le_smul_iff_of_pos_right w).mp z

end Splitting

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p E x : Mat ι}

theorem filter_corner (hp : IsStarProjection p) (h : IsSelfAdjoint E)
    (v : Separated p E) (c : Commute p E) (x : Mat ι) :
    p * low E x * (1-p) = 0 := by
  obtain ⟨b,a,hb,bl,br⟩ := resolve h
  have z (i j : ι) : b i * (p*low E x*(1-p)) * b j = 0 := by
    let L := b i * p
    let R := (1-p)*b j
    have hL : L*E = a i • L := by
      unfold L
      rw [mul_assoc,c.eq,← mul_assoc,bl,smul_mul_assoc]
    have hR : E*R = a j • R := by
      unfold R
      rw [← mul_assoc, (negR c.symm).eq,mul_assoc,br,mul_smul_comm]
    have y : L*p=L := by rw [show L=b i*p from rfl,mul_assoc,pm hp]
    have t : (1-p)*R=R := by rw [show R=(1-p)*b j from rfl,← mul_assoc,pm hp.one_sub]
    rw [show b i * (p*low E x*(1-p)) * b j = L * low E x * R by simp only [L,R,mul_assoc] ]
    by_cases lz : L=0
    · rw [lz,zero_mul,zero_mul]
    by_cases rz : R=0
    · rw [rz,mul_zero]
    have u := left_bound hp v hL y lz
    have w := right_bound hp v hR t rz
    exact element_low h hL hR (by linarith [gap_pos,neg_le_abs (a i-a j)]) x
  have w : (∑ i, b i) * (p*low E x*(1-p)) * (∑ j, b j) = 0 := by
    simp only [Finset.sum_mul,Finset.mul_sum,z,Finset.sum_const_zero]
  rwa [hb,one_mul,mul_one] at w

theorem low_split (hp : IsStarProjection p) (h : IsSelfAdjoint E)
    (v : Separated p E) (c : Commute p E) (hx : IsSelfAdjoint x) :
    Commute p (low E x) := by
  have a := filter_corner hp h v c x
  rw [mul_sub,mul_one,sub_eq_zero] at a
  have b := congrArg star a
  rw [star_mul, star_mul,star_mul, ps hp, (low_sa h hx).star_eq,← mul_assoc] at b
  exact a.trans b.symm

theorem separated_commute (hp : IsStarProjection p) (h : IsSelfAdjoint E)
    (v : Separated p E) (c : Commute p E) (hx : IsSelfAdjoint x) (k : Commute x E) :
    Commute p x := by
  have e (t : ℝ) : evolve E t x = x :=
    adj_fixed (adj_star_mem (wave_unit h _)) (by rw [wave_star h]; exact wave_comm k _)
  have z := low_split hp h v c hx
  simp only [low,e,integral_smul_const,f_total,one_smul] at z
  exact z

end Blocks

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Uniqueness of the transported block, without a choice of eigenvectors along the path -/

section Compression
variable {A : Type*} [CStarAlgebra A] {p E : A}

def block (p E : A) := p*E*p+(1-p)*E*(1-p)

theorem block_sa (hp : IsStarProjection p) (h : IsSelfAdjoint E) :
    IsSelfAdjoint (block p E) := by
  show star _ = _
  simp only [block,star_add,star_mul,ps hp,ps hp.one_sub,h.star_eq,mul_assoc]

theorem block_left (hp : IsStarProjection p) (E : A) : p*block p E=p*E*p := by
  simp only [block,mul_add,← mul_assoc,pm hp,
    show p*(1-p)=0 by rw [mul_sub,mul_one,pm hp,sub_self],zero_mul,add_zero]

theorem block_right (hp : IsStarProjection p) (E : A) : (1-p)*block p E=(1-p)*E*(1-p) := by
  simp only [block,mul_add,← mul_assoc,pm hp.one_sub,
    show (1-p)*p=0 by rw [sub_mul,one_mul,pm hp,sub_self],zero_mul,zero_add]

theorem block_comm (hp : IsStarProjection p) (E : A) : Commute p (block p E) := by
  show _*_=_*_
  rw [block_left hp]
  simp only [block,add_mul,mul_assoc, pm hp,show (1-p)*p=0 by rw [sub_mul,one_mul,pm hp,sub_self],
    mul_zero,add_zero]

theorem br_proj (hp : IsStarProjection p) (E : A) : ‖br p E‖ ≤ 2*‖E‖ :=
  (br_norm ..).trans (by nlinarith [mul_le_mul_of_nonneg_right (pn hp) (norm_nonneg E)])

theorem block_diff (hp : IsStarProjection p) (E : A) : ‖E-block p E‖ ≤ 2*‖br p E‖ := by
  have v : E-block p E = br p (br p E) := by
    rw [block,br,br,mul_sub p (p*E),sub_mul _ (E*p) p,← mul_assoc p p E,pm hp,
      mul_assoc E p p,pm hp]
    noncomm_ring
  rw [v]
  exact br_proj hp _

variable [PartialOrder A] [StarOrderedRing A]

theorem block_separated (hp : IsStarProjection p) (v : Separated p E) :
    Separated p (block p E) := by
  constructor
  · rw [block_left hp,mul_assoc _ p p,pm hp];exact v.small
  · rw [block_right hp,mul_assoc _ (1-p) (1-p),pm hp.one_sub];exact v.large

end Compression

section Uniqueness
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p E x : Mat ι}

theorem commutator_control (hp : IsStarProjection p) (h : IsSelfAdjoint E)
    (v : Separated p E) (hx : IsSelfAdjoint x) :
    ‖br p (low E x)‖ ≤ (8 * ‖x‖ * timeScale * 64) * ‖br p E‖ := by
  have c := low_split hp (block_sa hp h) (block_separated hp v) (block_comm hp E) hx
  have e := br_proj hp (low E x-low (block p E) x)
  rw [br_sub,br_eq c,sub_zero] at e
  apply e.trans
  have a := timeScale_pos
  have k := (low_diff h (block_sa hp h) x).trans
    (mul_le_mul_of_nonneg_left (block_diff hp E) (by positivity))
  exact (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Uniqueness

namespace JW
variable {N : ℕ} [NeZero N]

def Good (N : ℕ) [NeZero N] (s : ℝ) :=
  Commute (P N) (moved N s) ∧ Separated (P N) (moved N s)

theorem stable_block (hN : 2 < N) {a b : ℝ} (hab : a ≤ b)
    (ha : Commute (P N) (moved N a)) (h : ∀ t ∈ Icc a b, Separated (P N) (moved N t)) :
    Commute (P N) (moved N b) := by
  let Y (t : ℝ) := br (P N) (moved N t)
  let d (t : ℝ) := br (P N) (low (moved N t) (tangent N t))
  let C := 8 * ‖totalV N‖ * timeScale * 64
  have hd (t : ℝ) : HasDerivAt Y (d t) t := by
    have u := moved_deriv hN t
    have k := (u.const_mul (P N)).sub (u.mul_const (P N))
    have c : br (P N) (low (moved N t) (tangent N t) + (t*N) • (1:Register N)) = d t := by
      rw [br_add,br_eq ((Commute.one_right (P N)).smul_right (t*N)),add_zero]
    rw [← c]
    exact k
  have v (t : ℝ) (ht : t ∈ Ico a b) : ‖d t‖ ≤ C * ‖Y t‖ + 0 := by
    have k := commutator_control (proj (show 1 < N by omega)) (moved_sa hN t)
      (h t ⟨ht.1,ht.2.le⟩) (adj_sa (U N t) vself)
    rw [adj_norm ((path hN).unit _)] at k
    rw [add_zero]
    exact k
  have y : ‖Y a‖ ≤ 0 := by simp [Y,br_eq ha]
  have w := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := Y) (f' := d) (K := C)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) y v b (right_mem_Icc.mpr hab)
  have e : gronwallBound 0 C 0 (b-a) = 0 := by simp [gronwallBound]
  rw [e] at w
  exact sub_eq_zero.mp (norm_le_zero_iff.mp w)

theorem good_closed (hN : 2 < N) : IsClosed {s : ℝ | Good N s} := by
  have h := moved_cont hN
  have k (p : Register N) : Continuous (fun s => p*moved N s*p) :=
    (continuous_const.mul h).mul continuous_const
  have v := (isClosed_eq ((continuous_const (y := P N)).mul h)
    (h.mul (continuous_const (y := P N)))).inter
    ((isClosed_le (k (P N)) (continuous_const (y := gap • P N))).inter
    (isClosed_le (continuous_const (y := (11*gap) • (1-P N))) (k (1-P N))))
  convert v using 1
  ext s
  exact ⟨fun u => ⟨u.1,u.2.small,u.2.large⟩,
    fun u => ⟨u.1,⟨u.2.1,u.2.2⟩⟩⟩

end JW

end
end Theory.KitaevStrict
