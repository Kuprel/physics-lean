import math.ContinuousDifferential

/-!
# The Pauli–Lubanski invariant for the continuous-spin family
-/
namespace Theory.ContinuousGenerators
open MeasureTheory Filter SpinLittle ContinuousSpin PauliLubanski Matrix
open scoped ContinuousSpin ComplexConjugate Topology InnerProductSpace
noncomputable section
open CircleWeight LightModes
open Complex (I)

theorem restrict_translation (r : ℝ) (s : Bool) (a b : ℝ) (x : core) :
    (generator r s a b 0 x : Fiber) = translation r a b x := by
  apply (generator_rate r s a b 0 x).unique
  simpa [Rate,path] using strong_translation r s a b (x : Fiber)

theorem directions (r : ℝ) (s : Bool) :
    differential r s A = generator r s 1 0 0 ∧
    differential r s B = generator r s 0 1 0 ∧
    differential r s Jz = generator r s 0 0 1 := by
  exact ⟨by simpa [tangent] using coordinates r s 1 0 0,
    by simpa [tangent] using coordinates r s 0 1 0,
    by simpa [tangent] using coordinates r s 0 0 1⟩

theorem rotation_eigenvalue (r : ℝ) (s : Bool) (k : ℤ) :
    differential r s Jz (basis k) = (weight s k : ℂ) • basis k := by
  rw [(directions r s).2.2,generator_mode]
  simp [responseMode,up,downCoeff]

theorem quadratic (r : ℝ) (s : Bool) (x : core) :
    square (reference ray (differential r s)) x = (-(r^2):ℝ) • x := by
  rw [null_square, (directions r s).1,(directions r s).2.1]
  apply Subtype.ext
  simp only [LinearMap.neg_apply,LinearMap.add_apply,mul_apply_eq_comp,
    Submodule.coe_neg,Submodule.coe_add,restrict_translation,orbit_radius]
  exact (neg_smul (r^2) x.val).symm

theorem casimir (r : ℝ) (s : Bool) {L : Mat} (hL : Frame L) :
    square (response (L *ᵥ ray) L (differential r s)) = (-(r^2):ℝ) • 1 := by
  rw [invariant hL]
  exact LinearMap.ext (quadratic r s)

theorem shell (r : ℝ) (s : Bool) (F : Section 0 ray) (ψ : Wigner.Shell 0 → core) :
    Wsq F (differential r s) ψ = (-(r^2):ℝ) • ψ := by
  funext p
  rw [Wsq_eq,← F.carries p,casimir r s (F.proper p)]
  rfl

theorem magnitude (r : ℝ) : |-(r^2)| = r^2 := by simp

/-- The invariant computed on trigonometric polynomials has a unique continuous
extension to the whole fiber. -/
theorem extension (r : ℝ) (s : Bool) {L : Mat} (hL : Frame L) :
    ∃! T : Fiber →L[ℂ] Fiber, ∀ x : core,
      T x = (square (response (L *ᵥ ray) L (differential r s)) x : Fiber) := by
  let S : Fiber →L[ℂ] Fiber := (-(r^2):ℝ) • ContinuousLinearMap.id ℂ _
  have e (x : core) :
      S x = (square (response (L *ᵥ ray) L (differential r s)) x : Fiber) := by
    rw [casimir r s hL]; rfl
  refine ⟨S,e,?_⟩
  intro T h
  apply ContinuousLinearMap.ext
  intro x
  exact closure_minimal (s := (core : Set Fiber)) (t := {y | T y = S y})
    (fun y hy => (h ⟨y,hy⟩).trans (e ⟨y,hy⟩).symm)
    (isClosed_eq T.continuous S.continuous) (dense x)

/-- Characterize the full-shell operator without selecting pointwise
representatives of derivatives. Its value is the continuous extension on each fiber. -/
def OnPackets (F : Section 0 ray) (r : ℝ) (s : Bool) (T : Space →L[ℂ] Space) : Prop :=
  ∃ V : Wigner.Shell 0 → Fiber →L[ℂ] Fiber,
    (∀ p (x : core), V p x =
      (square (response p.momentum (F.frame p) (differential r s)) x : Fiber)) ∧
    ∀ ψ : Space, ∀ᵐ p ∂ShellMeasure.light, T ψ p = V p (ψ p)

theorem packets (r : ℝ) (s : Bool) (F : Section 0 ray) (T : Space →L[ℂ] Space) :
    OnPackets F r s T ↔ T = (-(r^2):ℝ) • ContinuousLinearMap.id ℂ Space := by
  let S : Fiber →L[ℂ] Fiber := (-(r^2):ℝ) • ContinuousLinearMap.id ℂ _
  have e (p : Wigner.Shell 0) (x : core) : S x =
      (square (response p.momentum (F.frame p) (differential r s)) x : Fiber) := by
    rw [← F.carries p,casimir r s (F.proper p)]
    rfl
  constructor
  · rintro ⟨V,h,k⟩
    have eq (p : Wigner.Shell 0) : V p = S := by
      apply (extension r s (F.proper p)).unique
      · intro x
        rw [F.carries p]
        exact h p x
      · intro x
        rw [F.carries p]
        exact e p x
    apply ContinuousLinearMap.ext
    intro ψ
    apply Lp.ext
    change ⇑(T ψ) =ᵐ[ShellMeasure.light] ⇑((-(r^2):ℝ) • ψ)
    filter_upwards [k ψ,Lp.coeFn_smul (-(r^2):ℝ) ψ] with p a b
    rw [a,eq,b]
    rfl
  · rintro rfl
    exact ⟨fun _ => S,e,fun ψ => Lp.coeFn_smul (-(r^2):ℝ) ψ⟩


end
end Theory.ContinuousGenerators
