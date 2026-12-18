import math.SchrodingerPDE
import math.SchrodingerDuhamel

/-!
# Stability of the spatial equation under changes of potential

An essential bound on the difference of two potentials on the time
interval in question suffices. The error grows at most linearly in
its length. Every estimate holds for arbitrary L² data.
-/
namespace Theory.SchrodingerMath.Potential
noncomputable section
open Complex MeasureTheory Set Interaction
open Theory.SchrodingerMath.Fourier
open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {c : ℝ} {V W : ℝ → X → ℝ} {ψ φ : ℝ → Space X}

theorem difference (h : Admissible volume V) (k : Admissible volume W) (s : ℝ)
    {C : ℝ} (hc : ∀ᵐ x ∂volume, |W s x - V s x| ≤ C) (u : Space X) :
    ‖operator k s u - operator h s u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  unfold operator
  filter_upwards [hc,Lp.coeFn_sub (mult (k.slice s) u) (mult (h.slice s) u),
    mult_ae (k.slice s) u,mult_ae (h.slice s) u] with x b e p q
  rw [e,Pi.sub_apply,p,q,← sub_mul,← ofReal_sub,norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

/-- Propagate the initial state with V, then integrate the difference
of the two potentials applied to the W solution along its orbit. -/
theorem duhamel (h : Admissible volume V) (k : Admissible volume W)
    (q : PDE c W φ) (a t : ℝ) :
    let U := unitary (evolution (Free.growth c)) (drive h)
    φ t - U a t (φ a) = ∫ s in a..t, U s t (-I • (operator k s (φ s) - operator h s (φ s))) :=
  Interaction.duhamel _ (free_tests c) (drive h) (regular k) ((pde_iff c k φ).mp q) a t

theorem stability (h : Admissible volume V) (k : Admissible volume W)
    (p : PDE c V ψ) (q : PDE c W φ) (a t : ℝ) {C : ℝ}
    (hc : ∀ s ∈ uIcc a t, ∀ᵐ x ∂volume, |W s x - V s x| ≤ C) :
    dist (ψ t) (φ t) ≤ dist (ψ a) (φ a) + C * ‖φ a‖ * |t-a| := by
  apply comparison _ (free_tests c) (drive h) (regular k)
    ((pde_iff c h ψ).mp p) ((pde_iff c k φ).mp q)
  intro s hs
  exact (difference h k s (hc s hs) (φ s)).trans_eq
    (congrArg (C * ·) (conserved k q q a s).2.1)

/-- Altering the potential on a spatial null set at each time has
no effect. The null set need not be the same at different times. -/
theorem insensitive (h : Admissible volume V) (k : Admissible volume W)
    (p : PDE c V ψ) (q : PDE c W φ) (a : ℝ) (eq : φ a = ψ a)
    (same : ∀ s, V s =ᵐ[volume] W s) : φ = ψ := by
  funext t
  apply Eq.symm
  apply dist_le_zero.mp
  have e := stability h k p q a t (C := 0) (fun s _ => by
    filter_upwards [same s] with x hx
    simp [hx])
  simpa [eq] using e

end
end Theory.SchrodingerMath.Potential
