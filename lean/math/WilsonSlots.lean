import math.WilsonPatches

/-!
# Differentiating a translated group of slots
-/

set_option autoImplicit false

namespace Theory.WilsonFlux
noncomputable section
open WilsonShell WilsonAxes Filter Topology Set Function

theorem commute_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : X ≃ₗᵢ[ℝ] X) (p w : X) (f g : X → ℂ) (d : DifferentiableAt ℝ g (U p))
    (e : g ∘ U =ᶠ[𝓝 p] f) :
    fderiv ℝ g (U p) (U w) = fderiv ℝ f p w := by
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  have a : HasFDerivAt U A p := A.hasFDerivAt
  have h := (d.hasFDerivAt.comp p a).fderiv
  exact DFunLike.congr_fun (h.symm.trans e.fderiv_eq) w

theorem affine_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℂ} {p : X} (h : DifferentiableAt ℝ f p) (w : X) :
    HasDerivAt (fun t : ℝ => (f (p + t • w)).re) (fderiv ℝ f p w).re 0 := by
  have a : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p
  have k : HasFDerivAt f (fderiv ℝ f p) (p + (0:ℝ) • w) := by
    rw [zero_smul,add_zero]
    exact h.hasFDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (k.comp_hasDerivAt 0 a)

abbrev Config (n : ℕ) := PiLp 2 (fun _ : Fin n => Point)

variable {n : ℕ}

def velocity (s : Finset (Fin n)) (v : Point) : Config n := ∑ i ∈ s, PiLp.single 2 i v

theorem velocity_at (s : Finset (Fin n)) (v : Point) (j : Fin n) :
    velocity s v j = if j ∈ s then v else 0 := by
  let p := PiLp.projₗ 2 (𝕜:=ℝ) (fun _ : Fin n => Point) j
  change p (∑ i ∈ s, PiLp.single 2 i v) = _
  have a (i : Fin n) : p (PiLp.single 2 i v) = if j = i then v else 0 :=
    PiLp.single_apply 2 Point i v j
  rw [map_sum]
  simp [a]

theorem group_deriv {f : Config n → ℂ} {p : Config n} (h : DifferentiableAt ℝ f p)
    (s : Finset (Fin n)) (v : Point) :
    HasDerivAt (fun t : ℝ => (f (p + t • velocity s v)).re)
      (∑ i ∈ s, fderiv ℝ f p (PiLp.single 2 i v)).re 0 := by
  rw [← map_sum]
  exact affine_deriv h _

end
end Theory.WilsonFlux
