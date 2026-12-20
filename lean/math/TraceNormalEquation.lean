import math.TracePolynomialCap

/-!
# Polynomial solutions of the graph projection equation

On each invariant cutoff the map 1 + T†T has trivial kernel and
hence is onto. Every polynomial input lies in some such cutoff.
No global boundedness of a trace field is required.
-/
namespace Theory.MatrixOscillator.TraceCap
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n]

def normal (a : Letter n) : Module.End ℂ (relative n) :=
  1 + step (flip a) * step a

theorem formula (a : Letter n) (p : relative n) :
    normal a p = p + step (flip a) (step a p) := rfl

theorem injective (a : Letter n) : Function.Injective (normal a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have t := congrArg (fun q => (⟪particleVector n p,particleVector n q⟫_ℂ).re) hp
  rw [formula,map_add,inner_add_right,← reverse_step,map_zero,inner_zero_right,
    Complex.add_re,Complex.zero_re] at t
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,Complex.ofReal_re] at t
  apply particle_injective n
  rw [map_zero,← norm_eq_zero]
  nlinarith [sq_nonneg ‖particleVector n (step a p)‖]

theorem stable (a : Letter n) {d : ℕ} (u : order a ≤ d) (p : relative n)
    (b : p ∈ cap n d) : normal a p ∈ cap n d := by
  rw [formula]
  exact (cap n d).add_mem b ((mem_cap _ _).mpr (round_trip a p u ((mem_cap _ _).mp b)))

theorem solve (a : Letter n) (p : relative n) :
    ∃ q, q + step (flip a) (step a q) = p := by
  let d := max (order a) p.val.totalDegree
  let L : cap n d →ₗ[ℂ] cap n d := (normal a).restrict (stable a (le_max_left _ _))
  have t : Function.Injective L := fun x y h => by
    have e := congrArg Subtype.val h
    exact Subtype.ext (injective a e)
  have b : p ∈ cap n d := (mem_cap _ _).mpr (le_max_right _ _)
  have onto : Function.Surjective L := LinearMap.surjective_of_injective
    (K := ℂ) (V := ↥(cap n d)) (f := L) t
  obtain ⟨q,hq⟩ := onto ⟨p,b⟩
  have e := congrArg Subtype.val hq
  exact ⟨q.val,e⟩

end
end Theory.MatrixOscillator.TraceCap
