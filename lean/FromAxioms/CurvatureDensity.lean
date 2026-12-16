import FromAxioms.BifurcationCharge
import FromAxioms.Horizon

/-!
# The curvature response of f(R) gravity

The normal-plane variation of the scalar curvature is 2. We compute
the differential in every curvature direction in an orthonormal frame.
The independent variables in the differential are Rⁱ_jab. The alternating
part of that differential is taken by the Noether charge.
-/

namespace FromAxioms.CurvatureDensity
noncomputable section
open BifurcationCharge
open scoped Real

def scalar (V : Curv) := ∑ b, sign b * ∑ a, V a b a b

theorem scalar_at {A ι : Type*} [CommRing A] [Algebra ℝ A] (p : Event ι A)
    (gi : Matrix Index Index A) (h : gi.map p.ev = Horizon.eta) :
    scalar p.R = p.ev (Curvature.scalar p.D.d (fun c u v => p.T.Γ (c,u,v)) gi) := by
  have he (i j : Index) : p.ev (gi i j) = if j = i then sign i else 0 := by
    change gi.map p.ev i j = _
    rw [h]
    fin_cases i <;> fin_cases j <;> norm_num [Horizon.eta,sign]
  simp [scalar,Curvature.scalar,Curvature.ricci,he,ite_mul,Event.R]

theorem scalar_line (R V : Curv) (t : ℝ) :
    scalar (R + t • V) = scalar R + t * scalar V := by
  simp only [scalar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    mul_add,← Finset.mul_sum]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem normal_scalar : scalar (plane boost) = 2 := by
  norm_num [scalar,plane,boost,sign,Fin.sum_univ_four,
    show (2 : Index) ≠ 0 by decide, show (2 : Index) ≠ 1 by decide,
    show (3 : Index) ≠ 0 by decide, show (3 : Index) ≠ 1 by decide]

def coefficient (k : ℝ) : Curv := fun a b i j =>
  if i = a then if j = b then k * sign b else 0 else 0

theorem contract (k : ℝ) (V : Curv) : pair (coefficient k) V = k * scalar V := by
  simp only [pair, coefficient, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_comm]
  simp only [scalar,Finset.mul_sum,mul_assoc]

theorem response (R : Curv) {f : ℝ → ℝ} {k : ℝ} (h : HasDerivAt f k (scalar R)) :
    Gradient (fun V => f (scalar V)) R (coefficient k) := by
  intro V
  simp only [contract,scalar_line]
  have hd : HasDerivAt (fun t : ℝ => scalar R + t * scalar V) (scalar V) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (scalar V)).const_add (scalar R))
  exact HasDerivAt.comp (h₂ := f) 0 (by simpa using h) hd

/-- Einstein–Hilbert plus a scalar curvature squared term. Coordinates
use x⁰ = ct. The volume density in an orthonormal frame is one. -/
def action (G c Λ α r : ℝ) := c^3 / (16*π*G) * (r - 2*Λ + α*r^2)

def slope (G c α r : ℝ) := c^3 / (16*π*G) * (1 + 2*α*r)

theorem action_deriv (G c Λ α r : ℝ) :
    HasDerivAt (action G c Λ α) (slope G c α r) r := by
  have h := hasDerivAt_id' r
  refine (((h.sub_const (2*Λ)).add ((h.pow 2).const_mul α)).const_mul
    (c^3 / (16*π*G))).congr_deriv ?_
  simp only [slope,Nat.cast_ofNat]
  ring

def density (G c Λ α : ℝ) (R : Curv) := action G c Λ α (scalar R)

theorem differential (G c Λ α : ℝ) (R : Curv) :
    Gradient (density G c Λ α) R (coefficient (slope G c α (scalar R))) :=
  response R (action_deriv G c Λ α (scalar R))

theorem normal_deriv (G c Λ α : ℝ) (R : Curv) :
    deriv (fun t : ℝ => density G c Λ α (R + t • plane boost)) 0 =
      c^3 / (8*π*G) * (1 + 2*α*scalar R) := by
  rw [(differential G c Λ α R (plane boost)).deriv,contract,normal_scalar,slope]
  ring

end
end FromAxioms.CurvatureDensity
