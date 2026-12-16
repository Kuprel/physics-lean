import FromAxioms.PacketOperators

/-!
# A common invariant domain

Smooth compactly supported packets are dense in L². Multiplication
by a smooth potential preserves them even if its higher derivatives
grow arbitrarily fast. Invariance here is under the operators. The
time-dependent theorem does not require compact support at later times.
-/
namespace FromAxioms.PacketDomain
noncomputable section
open ForceVariance MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff

open PacketOperators

def Core (ψ : Packet) := HasCompactSupport (ψ : Space → ℂ)

theorem x_core (j : Fin 3) {ψ : Packet} (h : Core ψ) : Core (X j ψ) := by
  have he : (⇑(X j ψ)) = (fun x : Space => (x j : ℂ)) * ⇑ψ := funext (X_apply j ψ)
  rw [Core, he]
  exact HasCompactSupport.mul_left h

theorem d_core (u : Space) {ψ : Packet} (h : Core ψ) : Core (∂_{u} ψ) :=
  HasCompactSupport.fderiv_apply ℝ h u

theorem smul_core (c : ℂ) {ψ : Packet} (h : Core ψ) : Core (c • ψ) :=
  HasCompactSupport.mul_left (f := fun _ => c) h

theorem p_core (j : Fin 3) {ψ : Packet} (h : Core ψ) : Core (P j ψ) :=
  smul_core _ (d_core _ h)

theorem add_core {ψ χ : Packet} (h : Core ψ) (g : Core χ) : Core (ψ + χ) :=
  HasCompactSupport.add h g

theorem kinetic_core (m : ℝ) {ψ : Packet} (h : Core ψ) : Core (kinetic m ψ) := by
  rw [kinetic, SchwartzMap.laplacian_eq_sum e, Fin.sum_univ_three]
  exact smul_core _ (add_core (add_core (d_core _ (d_core _ h)) (d_core _ (d_core _ h)))
    (d_core _ (d_core _ h)))

def interaction (V : Space → ℝ) (ψ : Packet) (x : Space) : ℂ := V x * ψ x

theorem interaction_core (V : Space → ℝ) {ψ : Packet} (h : Core ψ) :
    HasCompactSupport (interaction V ψ) :=
  HasCompactSupport.mul_left (f := fun x => (V x : ℂ)) h

theorem invariant {V : Space → ℝ} {B L : ℝ} (hv : Regular V B L) (m : ℝ)
    {ψ : Packet} (h : Core ψ) :
    (∀ j, Core (X j ψ) ∧ Core (P j ψ)) ∧
    ∃ Hψ : Packet, Core Hψ ∧ ∀ x, Hψ x = kinetic m ψ x + interaction V ψ x := by
  have hs : ContDiff ℝ ∞ (interaction V ψ) :=
    (Complex.ofRealCLM.contDiff.comp hv.smooth).mul (ψ.smooth ⊤)
  let W := (interaction_core V h).toSchwartzMap hs
  exact ⟨fun j => ⟨x_core j h, p_core j h⟩,
    kinetic m ψ + W, add_core (kinetic_core m h) (interaction_core V h), fun _ => rfl⟩

theorem dense : Dense {u : H | ∃ ψ, Core ψ ∧ state ψ = u} := by
  apply (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure Space))
    (F := ℂ) (p := 2) (by norm_num)).mono
  rintro u ⟨f, he, hc, hs⟩
  let ψ := hc.toSchwartzMap hs
  refine ⟨ψ, hc, Lp.ext ?_⟩
  exact (ψ.coeFn_toLp 2 volume).trans he.symm

end
end FromAxioms.PacketDomain
