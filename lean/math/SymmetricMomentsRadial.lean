import math.SymmetricMomentsRegion
import math.DropletMomentFit

/-!
# The radial moment criterion away from the zeroth moment

Tilting by the central power turns a moment law into a weighted
exponential law. A possible atom at zero vanishes under all five
positive powers.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law Represents atom)
variable {μ : Measure ℝ} {m a b k : ℕ} {A B w t : ℝ}

def spread (μ : Measure ℝ) (m k : ℕ) :=
  √(moment μ (m-k)*moment μ (m+k)) / moment μ m

theorem terms {x : ℝ} (p : 0 ≤ x) (u : k < m) :
    x^m * exp (-((k:ℝ)*log x)) = x^(m-k) ∧
    x^m * exp ((k:ℝ)*log x) = x^(m+k) := by
  rcases p.eq_or_lt with rfl|r
  · simp [zero_pow (by omega : m ≠ 0),zero_pow (by omega : m-k ≠ 0),
      zero_pow (by omega : m+k ≠ 0)]
  rw [exp_neg,exp_natCast_mul,exp_log r,pow_add]
  refine ⟨?_,rfl⟩
  rw [← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ r.ne'),← pow_add,Nat.sub_add_cancel u.le]

theorem radial (l : Law μ) (u : k < m) :
    Sample μ (fun x => x^m) log k (moment μ (m-k)) (moment μ (m+k)) := by
  have lo : (fun x => x^m * exp (-((k:ℝ)*log x))) =ᵐ[μ] fun x => x^(m-k) :=
    l.support.mono fun x p => (terms p u).1
  have hi : (fun x => x^m * exp ((k:ℝ)*log x)) =ᵐ[μ] fun x => x^(m+k) :=
    l.support.mono fun x p => (terms p u).2
  exact ⟨(l.finite _).congr lo.symm,(l.finite _).congr hi.symm,
    integral_congr_ae lo,integral_congr_ae hi⟩

theorem radial_forced (l : Law μ) (p : 0 < a) (q : a < b) (u : b < m) :
    allowed a b (spread μ m a) (spread μ m b) :=
  forced (radial l (q.trans u)) (radial l u) (by exact_mod_cast p) (by exact_mod_cast q)
    (l.pos _) (l.pos _) (l.pos _) (l.pos _) (l.finite _)
    (l.support.mono fun _ h => pow_nonneg h _) (l.pos _) rfl

def powers (m : ℕ) (w t : ℝ) (j : ℕ) := mix w t ((j:ℝ)-m)

theorem realizes_powers (m : ℕ) (p : 0 < w) (q : w < 1) (t : ℝ) :
    Represents (powers m w t) := by
  have e : powers m w t = fun j => (w*exp (-(m*t)))*(exp t)^j +
      ((1-w)*exp (m*t))*(exp (-t))^j := by
    funext j
    simp only [powers,mix,← exp_natCast_mul,mul_assoc,← exp_add]
    congr 3 <;> ring
  rw [e]
  exact (atom (mul_pos p (exp_pos _)) (exp_pos _)).add
    (atom (mul_pos (sub_pos.mpr q) (exp_pos _)) (exp_pos _))

theorem realize_spread (e : ∀ j, moment μ j = powers m w t j) (u : k ≤ m)
    (h : realizes (distribution w t) k A) (p : 0 < w) (q : w < 1) : spread μ m k = A := by
  obtain ⟨L,R,_,_,d,rfl⟩ := h
  have r := sample p.le q.le t k
  have x := d.low.symm.trans r.low
  have y := d.high.symm.trans r.high
  rw [spread,e,e,e,x,y,powers,powers,powers,Nat.cast_sub u,Nat.cast_add,
    sub_right_comm,sub_self,zero_sub,add_sub_cancel_left]
  have z : mix w t 0 = 1 := by simp [mix]
  rw [z,div_one]

theorem radial_complete (p : 0 < a) (q : a < b) (u : b < m) :
    (∃ μ, Law μ ∧ spread μ m a = A ∧ spread μ m b = B) ↔ allowed a b A B := by
  constructor
  · rintro ⟨_,l,rfl,rfl⟩
    exact radial_forced l p q u
  intro h
  obtain ⟨w,t,x,y,r,s⟩ := two_point (by exact_mod_cast p) (by exact_mod_cast q) h
  obtain ⟨μ,l,e⟩ := realizes_powers m x y t
  exact ⟨μ,l,realize_spread e (q.trans u).le r x y,realize_spread e u.le s x y⟩

end
end Theory.SymmetricMoments
