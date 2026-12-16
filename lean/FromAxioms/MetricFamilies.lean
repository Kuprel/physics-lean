import FromAxioms.LieCurvature

/-!
# Differentiating an actual family of metrics

Allow an extra parameter derivative commuting with the patch derivatives.
For smooth families this is the ordinary partial derivative in coordinate
zero, with the coordinates of the patch held fixed.
-/
namespace FromAxioms.MetricFamilies
noncomputable section
open Curvature Matrix
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
open MetricJets
variable (δ : Fin n → Derivation ℝ A A)

open CurvedVariation InfinitesimalChart
variable (T : Derivation ℝ A A)
variable {g q : Mat n A}

theorem connection_derivative (hc : ∀ i f, T (δ i f) = δ i (T f)) (hg : gᵀ = g) (hi : g * q = 1) :
    (fun i => dMat T (leviCivita δ g q i)) = connectionChange δ g q (dMat T g) := by
  have ht := leviCivita_torsion_free δ g q hg
  have hm := leviCivita_compatible δ g q hg hi
  symm
  apply determined δ hg hi (by rw [← dMat_transpose, hg]) ht hm
  · intro i a b
    exact congrArg T (ht i a b)
  · intro i
    have he := congrArg (dMat T) (hm i)
    have ec : dMat T (dMat (δ i) g) = dMat (δ i) (dMat T g) := by
      ext a b
      exact hc i _
    rw [ec, dMat_add, dMat_mul, dMat_mul, dMat_transpose] at he
    exact he

theorem ricci_derivative (hc : ∀ i f, T (δ i f) = δ i (T f)) (hg : gᵀ = g) (hi : g * q = 1) :
    dMat T (ricci δ (leviCivita δ g q)) = ricciChange δ g q (dMat T g) := by
  rw [ricciChange, ← connection_derivative δ T hc hg hi]
  let Γ := leviCivita δ g q
  have he (i j) : dMat T (dMat (δ i) (Γ j)) = dMat (δ i) (dMat T (Γ j)) := by
    ext a b
    exact hc i _
  have hr (i j) : dMat T (curvature δ Γ i j) =
      riemannChange δ Γ (fun a => dMat T (Γ a)) i j := by
    rw [curvature, dMat_sub, dMat_add, dMat_sub, dMat_mul, dMat_mul, he, he]
    rfl
  ext b d
  rw [dMat_apply, ricci, map_sum]
  exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (hr a d) a) b

theorem einstein_derivative (hc : ∀ i f, T (δ i f) = δ i (T f)) (hg : gᵀ = g) (hi : g * q = 1) :
    dMat T (einstein δ (leviCivita δ g q) g q) = einsteinChange δ g q (dMat T g) := by
  have hq : dMat T q = invChange q (dMat T g) := by
    have he := congrArg (dMat T) hi
    rw [dMat_mul, dMat_one] at he
    have e := congrArg (q * ·) he
    simp only [mul_add, ← mul_assoc, inverse_left g q hi, one_mul, mul_zero] at e
    exact eq_neg_of_add_eq_zero_right e
  have hs : T (Curvature.scalar δ (leviCivita δ g q) q) = scalarChange δ g q (dMat T g) := by
    rw [scalarChange, ← hq, ← ricci_derivative δ T hc hg hi]
    simp only [Curvature.scalar, pairing, map_sum, Derivation.leibniz, smul_eq_mul,
      dMat_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [einstein, dMat_sub, dMat_smul, ricci_derivative δ T hc hg hi,
    show ∀ f, T ((1/2 : ℝ) • f) = (1/2 : ℝ) • T f from fun f => T.toLinearMap.map_smul _ f, hs]
  rfl

abbrev Family (n : ℕ) := Mat n (SmoothFn (n+1))
abbrev spatial (n : ℕ) := fun i : Fin n => smoothD (n+1) i.succ
abbrev parameter (n : ℕ) := smoothD (n+1) 0

def Varies (S U : Family n) : Prop :=
  ∀ (a b : Fin n) (x : Fin (n+1) → ℝ),
    HasDerivAt (fun t : ℝ => (S a b).val (x + t • Pi.single 0 1)) ((U a b).val x) 0

theorem parameter_derivative (S : Family n) : Varies S (dMat (parameter n) S) := by
  intro a b x
  let e := (Pi.single 0 1 : Fin (n+1) → ℝ)
  have hc : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have hf := (smooth_differentiable (S a b) (x + (0 : ℝ) • e)).hasFDerivAt
  have he := hf.comp_hasDerivAt 0 hc
  simp only [zero_smul, add_zero, Function.comp_def] at he
  exact he

/-- The ordinary parameter derivatives of both tensors, evaluated
pointwise in a smooth one-parameter family in any dimension. -/
theorem first_variations {G Q : Family n} (hg : Gᵀ = G) (hi : G * Q = 1) :
    let D := spatial n
    let H := dMat (parameter n) G
    let Γ := leviCivita D G Q
    Varies (ricci D Γ) (ricciChange D G Q H) ∧
      Varies (einstein D Γ G Q) (einsteinChange D G Q H) := by
  have hc : ∀ i f, parameter n (spatial n i f) = spatial n i (parameter n f) :=
    fun i f => smoothD_commuting (n+1) 0 i.succ f
  constructor
  · rw [← ricci_derivative _ _ hc hg hi]
    exact parameter_derivative _
  · rw [← einstein_derivative _ _ hc hg hi]
    exact parameter_derivative _

end
end FromAxioms.MetricFamilies
