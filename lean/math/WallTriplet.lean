import math.WallSignal

/-!
# A three-point test on autocorrelations

The negative of an odd detector's correlation defines a positive
two-by-two matrix at successive equally spaced shifts. A near
perfect prediction therefore constrains the target at those three
shifts.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def form (r a b c : ℝ) := r^2*a-2*r*b+c

def test (s h r : ℝ) := form r (signal s) (signal (s+h)) (signal (s+(h+h)))

theorem transfer {r A B C a b c E : ℝ}
    (p : 0 ≤ r) (u : |A-a| ≤ E) (v : |B-b| ≤ E) (w : |C-c| ≤ E)
    (d : form r A B C ≤ 0) : form r a b c ≤ (r+1)^2*E := by
  have j := mul_le_mul_of_nonneg_left (abs_le.mp u).1 (sq_nonneg r)
  have k := mul_le_mul_of_nonneg_left (abs_le.mp v).2 p
  unfold form at *
  linarith only [d,j,k,(abs_le.mp w).1]

theorem normalize {r A B C a b c V η : ℝ}
    (p : 0 ≤ r) (z : 0 < V)
    (u : |A-a| ≤ 4*η*V) (v : |B-b| ≤ 4*η*V) (w : |C-c| ≤ 4*η*V)
    (d : form r A B C ≤ 0) :
    form r (a/V) (b/V) (c/V) ≤ 4*(r+1)^2*η := by
  have e : form r a b c / V ≤ 4*(r+1)^2*η := (div_le_iff₀ z).mpr
    ((transfer p u v w d).trans_eq (by ring))
  simpa only [form,sub_div,add_div,mul_div_assoc] using e

theorem test_limit {X : Type*} {l : Filter X} {f g t : X → ℝ} {s h : ℝ} (r : ℝ)
    (u : Tendsto f l (𝓝 (signal s))) (v : Tendsto g l (𝓝 (signal (s+h))))
    (w : Tendsto t l (𝓝 (signal (s+(h+h))))) :
    Tendsto (fun x => form r (f x) (g x) (t x)) l (𝓝 (test s h r)) :=
  ((u.const_mul (r^2)).sub (v.const_mul (2*r))).add w

theorem ceiling {X : Type*} {l : Filter X} {f g t : X → ℝ} {s h η : ℝ} (r : ℝ)
    (u : Tendsto f l (𝓝 (signal s))) (v : Tendsto g l (𝓝 (signal (s+h))))
    (w : Tendsto t l (𝓝 (signal (s+(h+h)))))
    (e : 4*(r+1)^2*η < test s h r) :
    ∀ᶠ x in l, 4*(r+1)^2*η < form r (f x) (g x) (t x) :=
  (test_limit r u v w).eventually (lt_mem_nhds e)

end
end Theory.WallGradient
