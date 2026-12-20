import math.DropletEquation
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Horizontal derivatives of the LLM kernel

A complex combination of two real derivatives cancels the derivative
of the numerator. Dividing out its numerical coefficient leaves the
original kernel multiplied by a power of the displacement over the
squared distance.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open Complex

def offset (a b : ℝ) : ℂ := -((a:ℂ) + b*I)
def ray (a b y : ℝ) : ℂ := offset a b / (den a b y:ℂ)
def jet (k : ℕ) (a b y : ℝ) := (base a b y:ℂ) * ray a b y ^ k

def slope (k : ℕ) (d : ℂ) (c a b y : ℝ) : ℂ :=
  let s := -(c:ℂ) / (den a b y:ℂ)
  let u := ray a b y
  4*s*(base a b y:ℂ) * u^k +
    (base a b y:ℂ) * ((k:ℂ) * u^(k-1) * (-d/(den a b y:ℂ) + 2*s*u))

theorem combine (k : ℕ) (a b y : ℝ) :
    slope k 1 a a b y + I * slope k I b a b y = 2*((k:ℂ)+2)*jet (k+1) a b y := by
  have e : -(a:ℂ)/(den a b y:ℂ) + I * (-(b:ℂ)/(den a b y:ℂ)) = ray a b y := by
    rw [ray,offset]
    ring
  have t : (k:ℂ) * ray a b y ^ (k-1) * ray a b y = (k:ℂ) * ray a b y ^ k := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one,mul_assoc,← pow_succ]
  dsimp only [slope,jet]
  rw [pow_succ]
  linear_combination
    (4*(base a b y:ℂ)*ray a b y ^ k + 2*(base a b y:ℂ)*k*ray a b y ^ (k-1)*ray a b y) * e +
    2*(base a b y:ℂ)*ray a b y * t -
    (base a b y:ℂ)*k*ray a b y ^ (k-1)/(den a b y:ℂ) * I_sq

variable {a b c y t : ℝ} {d : ℂ}

theorem jet_rate (k : ℕ) (hy : 0 < y) {A B : ℝ → ℝ}
    (ha : A t = a) (hb : B t = b)
    (hv : HasDerivAt (fun s => offset (A s) (B s)) (-d) t)
    (hg : HasDerivAt (fun s => den (A s) (B s) y) (2*c) t) :
    HasDerivAt (fun s => jet k (A s) (B s) y) (slope k d c a b y) t := by
  subst a b
  have p := den_pos (A t) (B t) hy
  have v := Complex.ofReal_ne_zero.mpr p.ne'
  have l : HasDerivAt (fun s => ray (A s) (B s) y)
      (-d/(den (A t) (B t) y:ℂ) +
        2*(-(c:ℂ)/(den (A t) (B t) y:ℂ))*ray (A t) (B t) y) t := by
    apply (hv.div hg.ofReal_comp v).congr_deriv
    rw [ray]
    push_cast
    field_simp
    ring
  have r : HasDerivAt (fun s => (base (A s) (B s) y:ℂ))
      (4*(-(c:ℂ)/(den (A t) (B t) y:ℂ))*(base (A t) (B t) y:ℂ)) t := by
    apply ((hasDerivAt_const t (y^2)).div (hg.pow 2) (pow_ne_zero _ p.ne')).ofReal_comp.congr_deriv
    simp only [Pi.pow_apply,base]
    push_cast
    field_simp
    ring
  exact r.mul (l.pow k)

theorem jet_x (k : ℕ) (a b : ℝ) (hy : 0 < y) :
    HasDerivAt (fun s => jet k s b y) (slope k 1 a a b y) a := by
  apply jet_rate k hy (A := id) (B := fun _ => b) rfl rfl
  · simpa only [ofReal_one] using! (((hasDerivAt_id' a).ofReal_comp.add_const ((b:ℂ)*I)).neg)
  simpa [den] using (((hasDerivAt_id' a).pow 2).add_const (b^2)).add_const (y^2)

theorem jet_b (k : ℕ) (a b : ℝ) (hy : 0 < y) :
    HasDerivAt (fun s => jet k a s y) (slope k I b a b y) b := by
  apply jet_rate k hy (A := fun _ => a) (B := id) rfl rfl
  · simpa only [ofReal_one,one_mul] using! ((((hasDerivAt_id' b).ofReal_comp.mul_const I).const_add (a:ℂ)).neg)
  simpa [den] using (((hasDerivAt_id' b).pow 2).const_add (a^2)).add_const (y^2)

end
end Theory.Droplet.Multipole
