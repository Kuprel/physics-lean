import math.WardRadialIdentity
import math.JointShellSuppression

/-!
# Conservation and positivity imply the spectral comparison

The combined state is the scalar trace plus L² times the time-time
entry. Its squared norm supplies a positive spectral term that can
be dropped in estimates.
-/
namespace Theory.WardRadial
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real JointShell
open scoped InnerProductSpace Classical

variable {a b f g : ℝ → ℝ} {p q r s t u v w : ℝ}
variable {X : Type} [MeasurableSpace X] {t L : ℝ} {V : Set (ℝ × ℝ)}

variable {A B D : Data X}

def read (D : Data X) := response D (fun _ => 1)

theorem read_eq (D : Data X) (t : ℝ) (x : Vec) :
    read D t x = ∫ z, exp (-t*D.E z) * cos ⟪D.P z,x⟫_ℝ ∂D.law := by
  apply integral_congr_ae
  filter_upwards with z
  rw [phase,one_mul,mul_comm]

theorem mass_derivative (D : Data X) (p : 0 < t) (x : Vec) :
    laplacian (read D) t x = response D (fun z => D.mass z ^ 2) t x := by
  unfold read
  simpa only [one_mul] using physical (unit D) p x

theorem time_derivative (D : Data X) (p : 0 < t) (x : Vec) :
    deriv (deriv fun s => read D (t+s) x) 0 = response D (fun z => D.E z ^ 2) t x := by
  unfold read
  simpa only [one_mul] using time_second (unit D) p x

theorem Law.read_lap (h : Law a b) (d : ∀ t > 0, ∀ x, scalar a b t x = read D t x)
    (p : 0 < t) (x : Vec) :
    3*laplacian (tensor a b) t x =
    response D (fun z => D.mass z ^ 2) t x - response D (fun z => D.E z ^ 2) t x := by
  have e : (fun s => scalar a b (t+s) x) =ᶠ[𝓝 (0:ℝ)] fun s => read D (t+s) x := by
    filter_upwards [lt_mem_nhds (neg_lt_zero.mpr p)] with s q using d _ (by linarith) _
  rw [h.identity p,JointShell.congr p d x,e.deriv.deriv_eq,time_derivative D p,mass_derivative D p]

theorem Law.balance (h : Law a b) (d : ∀ t > 0, ∀ x, scalar a b t x = read D t x)
    (e : ∀ t > 0, ∀ x, read A t x =
      read D t x + L^4*read B t x + 2*L^2*tensor a b t x) :
    WardBalance D B A L := by
  intro t p x
  have q : Regular (read D) := (unit D).regular
  have r : Regular (read B) := (unit B).regular
  have k := JointShell.congr p (f:=read A)
    (g:=fun t x => read D t x + L^4*read B t x + 2*L^2*tensor a b t x) e x
  rw [(q.add (r.scale (L^4))).sum_lap (h.tensor_regular.scale (2*L^2)) p x,
    q.sum_lap (r.scale (L^4)) p x,r.scale_lap _ p x,h.tensor_regular.scale_lap _ p x,
    mass_derivative A p,mass_derivative D p,mass_derivative B p] at k
  simp only [Term.reading,timeTerm,massTerm,Nat.mul_zero,pow_zero,mul_one]
  linear_combination 3*k + 2*L^2*(h.read_lap d p x)

end
end Theory.WardRadial
