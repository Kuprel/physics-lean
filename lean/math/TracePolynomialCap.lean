import math.TraceDomains
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# A finite-dimensional invariant domain for a trace followed by its adjoint

On the particle side the trace action and its formal adjoint change
the polynomial degree by opposite amounts. The composition therefore
preserves every sufficiently large degree cutoff, in either order.
-/
namespace Theory.MatrixOscillator.TraceCap
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock
open scoped InnerProductSpace

theorem lower_degree {ι : Type} [Fintype ι] {e : ι → ι} (he : Function.Involutive e)
    {d k : ℕ} {P f : Poly ι} (h : P.IsHomogeneous k) (b : f.totalDegree ≤ k+d) :
    (lower e k P f).totalDegree ≤ d := by
  classical
  rw [totalDegree,Finset.sup_le_iff]
  intro s hs
  change s.degree ≤ d
  by_contra! u
  have z : ⟪embed (monomial s 1),embed (lower e k P f)⟫_ℂ = 0 := by
    rw [← lower_adjoint he h,overlap_part (h.mul (isHomogeneous_monomial _ rfl)),
      homogeneousComponent_eq_zero _ _ (b.trans_lt (Nat.add_lt_add_left u k)),map_zero,inner_zero_right]
  rw [against_monomial,star_one,mul_one] at z
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos s).ne')
    (mem_support_iff.mp hs)) z

variable {n : ℕ} [NeZero n]

def step (a : Letter n) : Module.End ℂ (relative n) :=
  (operate id (particlePower n) a).restrict (fun _ h => operate_relative a h)

theorem reverse_step (a : Letter n) (p q : relative n) :
    ⟪particleVector n (step a p),particleVector n q⟫_ℂ =
      ⟪particleVector n p,particleVector n (step (flip a) q)⟫_ℂ := by
  change ⟪unitFactor n • embed (operate id (particlePower n) a p.val),
      unitFactor n • embed q.val⟫_ℂ = ⟪unitFactor n • embed p.val,
      unitFactor n • embed (operate id (particlePower n) (flip a) q.val)⟫_ℂ
  simp only [inner_smul_left,inner_smul_right,
    operate_pair (e := id) (fun _ => rfl) (particle_homogeneous n)]

theorem round_trip (a : Letter n) (p : relative n) {d : ℕ}
    (u : order a ≤ d) (hp : p.val.totalDegree ≤ d) :
    (step (flip a) (step a p)).val.totalDegree ≤ d := by
  have h := particle_homogeneous n (order a)
  have w : Function.Involutive (id : Fin n → Fin n) := fun _ => rfl
  change (operate id (particlePower n) (flip a)
    (operate id (particlePower n) a p.val)).totalDegree ≤ d
  rcases a with ⟨i,b⟩
  have k : order (n := n) (i,b) = i.val+2 := rfl
  rw [k] at h u
  cases b
  · have b := lower_degree (d := d-(i.val+2)) w h (f := p.val) (by omega)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add h.totalDegree_le b).trans (by omega))
  · exact lower_degree w h ((totalDegree_mul _ _).trans (Nat.add_le_add h.totalDegree_le hp))

def cap (n d : ℕ) : Submodule ℂ (relative n) :=
  (restrictTotalDegree (Fin n) ℂ d).comap (relative n).subtype

omit [NeZero n] in
theorem mem_cap (p : relative n) (d : ℕ) :
    p ∈ cap n d ↔ p.val.totalDegree ≤ d := mem_restrictTotalDegree _ _ _

instance finite (n d : ℕ) : FiniteDimensional ℂ (cap n d) := by
  let L : cap n d →ₗ[ℂ] restrictTotalDegree (Fin n) ℂ d :=
    ((relative n).subtype.comp (cap n d).subtype).codRestrict _ fun x => x.property
  have hinj : Function.Injective L := by
    intro x y h
    have t := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext t)
  exact FiniteDimensional.of_injective L hinj

end
end Theory.MatrixOscillator.TraceCap
