import FromAxioms.ActionBasis
import FromAxioms.SpinorContractions
import FromAxioms.InternalContractions
import FromAxioms.ActionBoundary
import FromAxioms.EinsteinFrame
import FromAxioms.ChargeTests

/-!
# The leading gravity and matter action for the minimal multiplets

We separate the grading by species from contractions of the slots
within each grade. The polynomial may have arbitrary flavour tensors.
There are no restrictions on the number of generations except positivity.
Metric, scalar, gauge, Weyl and Yukawa contractions are reduced in the
original field variables. In particular the mixed curvature term is
retained here. Boundary terms are dealt with in ActionBoundary.
-/
namespace FromAxioms.LeadingAction
open ActionBasis Charges SpinorContractions InternalContractions
noncomputable section

section Gauge

abbrev Weak := Mat (Fin 2)
abbrev Colour := Mat (Fin 3)
abbrev G := ℂ × Weak × Colour
abbrev Pairing := G →ₗ[ℂ] G →ₗ[ℂ] ℂ

def U : ℂ →ₗ[ℂ] G := LinearMap.inl _ _ _
def W : Weak →ₗ[ℂ] G := (LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _)
def C : Colour →ₗ[ℂ] G := (LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)

def adj (x y : G) : G :=
  (0,GaugeCurvature.comm x.2.1 y.2.1,GaugeCurvature.comm x.2.2 y.2.2)

def gaugeSymmetry (B : Pairing) :=
  (∀ X Y, B X Y = B Y X) ∧ ∀ X Y Z, B (adj X Y) Z + B Y (adj X Z) = 0

private theorem restrict {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
    (L : Mat I →ₗ[ℂ] G) (pres : ∀ x y, adj (L x) (L y) = L (GaugeCurvature.comm x y))
    {B : Pairing} (h : gaugeSymmetry B) :
    ∃ c : ℂ, ∀ x y : Mat I, x.trace = 0 → B (L x) (L y) = c * (x*y).trace := by
  let K : Form I := ((B.comp L).flip.comp L).flip
  have inv : invariant K := by
    refine ⟨fun x y => h.1 _ _,?_⟩
    intro x y z
    have hx := h.2 (L x) (L y) (L z)
    rw [pres,pres] at hx
    exact hx
  exact adjoint inv

private theorem orthogonal {I : Type} [Fintype I] [DecidableEq I]
    (L : Mat I →ₗ[ℂ] G) (pres : ∀ x y, adj (L x) (L y) = L (GaugeCurvature.comm x y))
    {B : Pairing} (h : gaugeSymmetry B) (x : Mat I) (hx : x.trace = 0)
    (Z : G) (commutes : ∀ a, adj (L a) Z = 0) : B (L x) Z = 0 := by
  apply no_mixing ((B.flip Z).comp L) _ x hx
  intro a b
  have hh := h.2 (L a) (L b) Z
  rw [pres,commutes,map_zero,add_zero] at hh
  exact hh

private theorem weak_pres (x y : Weak) : adj (W x) (W y) = W (GaugeCurvature.comm x y) := by
  change (0,GaugeCurvature.comm x y,GaugeCurvature.comm (0 : Colour) 0) = (_,_,0)
  simp [GaugeCurvature.comm]

private theorem colour_pres (x y : Colour) : adj (C x) (C y) = C (GaugeCurvature.comm x y) := by
  change (0,GaugeCurvature.comm (0 : Weak) 0,GaugeCurvature.comm x y) = (_,0,_)
  simp [GaugeCurvature.comm]

/-- A single unrestricted symmetric invariant form on the entire gauge
algebra gives three kinetic coefficients and no cross terms. -/
theorem gauge_form (B : Pairing) (h : gaugeSymmetry B) :
    ∃ a b c : ℂ, ∀ u v : ℂ, ∀ x y : Weak, ∀ p q : Colour,
      x.trace = 0 → y.trace = 0 → p.trace = 0 → q.trace = 0 →
      B (u,x,p) (v,y,q) = a*u*v + b*(x*y).trace + c*(p*q).trace := by
  obtain ⟨b,hb⟩ := restrict W weak_pres h
  obtain ⟨c,hc⟩ := restrict C colour_pres h
  refine ⟨B (U 1) (U 1),b,c,?_⟩
  intro u v x y p q hx hy hp hq
  have wu (r : Weak) (hr : r.trace = 0) (s : ℂ) : B (W r) (U s) = 0 := by
    apply orthogonal W weak_pres h r hr
    intro t
    simp [adj,W,U,GaugeCurvature.comm]
  have cu (r : Colour) (hr : r.trace = 0) (s : ℂ) : B (C r) (U s) = 0 := by
    apply orthogonal C colour_pres h r hr
    intro t
    simp [adj,C,U,GaugeCurvature.comm]
  have cw (r : Colour) (hr : r.trace = 0) (s : Weak) : B (C r) (W s) = 0 := by
    apply orthogonal C colour_pres h r hr
    intro t
    simp [adj,C,W,GaugeCurvature.comm]
  have split (z : ℂ) (r : Weak) (s : Colour) : (z,r,s) = U z + W r + C s := by
    simp [U,W,C]
  rw [split,split]
  simp only [map_add,LinearMap.add_apply,h.1 (U u) (W y),h.1 (U u) (C q),h.1 (W x) (C q),
    wu x hx,wu y hy,cu p hp,cu q hq,cw p hp,cw q hq,hb x y hx,hc p q hp,add_zero,zero_add]
  have scale (z : ℂ) : U z = z • U 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  rw [scale u,scale v,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

end Gauge

section Matter

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def neutral (K : Mat I) := ∀ i j, i ≠ j → K * E i j = E i j * K

private theorem scalar {K : Mat I} (h : neutral K) (o i j : I) :
    K i j = K o o * (1 : Mat I) i j := by
  rcases subsingleton_or_nontrivial I with hI|hI
  · rw [Subsingleton.elim i o,Subsingleton.elim j o,Matrix.one_apply_eq,mul_one]
  · obtain ⟨c,rfl⟩ := (fundamental K).mp h
    simp

/-- Both weak and colour matrices are unconstrained before imposing
invariance. A singleton index means that the field is a singlet. -/
theorem fermion (T : I → I → J → J → Tensor) (p : I) (q : J)
    (spin : ∀ i j a b, lorentz (T i j a b))
    (col : ∀ a b x y u v, neutral (.of fun i j => T i j a b x y u v))
    (wk : ∀ i j x y u v, neutral (.of fun a b => T i j a b x y u v)) :
    ∃ c : ℂ, ∀ i j a b x y u v, T i j a b x y u v =
      c * (1 : Mat I) i j * (1 : Mat J) a b * wedge x y * wedge u v := by
  refine ⟨T p p q q e f e f,?_⟩
  intro i j a b x y u v
  have hc := scalar (col a b x y u v) p i j
  have hw := scalar (wk p p x y u v) q a b
  simp only [Matrix.of_apply] at hc hw
  rw [hc,hw,(kinetic_iff _).mp (spin p p q q)]
  ring

/-- The first pair are Weyl spinors, the second pair are weak
doublets. Use the dual doublet for the conjugate Higgs. The two
group actions are independent, including on entangled tensors. -/
theorem yukawa_form (T : I → I → Tensor) (p : I)
    (spin : ∀ i j a b c d, a*d-b*c = 1 → ∀ x y,
      T i j (act a b c d x) (act a b c d y) = T i j x y)
    (wk : ∀ i j x y, weak (T i j x y))
    (col : ∀ x y u v, neutral (.of fun i j => T i j x y u v)) :
    ∃ c : ℂ, ∀ i j x y u v, T i j x y u v =
      c * (1 : Mat I) i j * wedge x y * wedge u v := by
  refine ⟨T p p e f e f,?_⟩
  intro i j x y u v
  have hc := scalar (col x y u v) p i j
  simp only [Matrix.of_apply] at hc
  have hw : weak (T p p) := fun a b h => spin p p _ _ _ _
    (by rw [neg_mul,sub_neg_eq_add,mul_comm (star b),h])
  rw [hc,(weak_iff _).mp hw,LinearMap.smul_apply,LinearMap.smul_apply,
    (weak_iff _).mp (wk p p e f),smul_eq_mul,smul_eq_mul]
  ring

end Matter

section Metric
open Matrix Curvature ActionBoundary
variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (g gi : FirstOrderAction.Mat 4 A) (s : A)

/-- Reduction in the original metric. Free coefficients for the
metric contractions of curvature and field strength, and both ways
of taking two derivatives on the Higgs. The right hand side is in
the variables of EinsteinFrame.leading, plus the exact flux. -/
theorem bosonic (hg : gᵀ = g) (hi : g * gi = 1)
    (F : FirstOrderAction.Mat 4 A) (hf : Fᵀ = -F)
    (W₁ : Fin 4 → FirstOrderAction.Mat 2 A) (u v : Fin 2 → A)
    (a m l ξ ρ x y z p q r t α β : A) :
    let M := Matrix.of fun i j => ActionBoundary.dual (δ i) (W₁ i) u ⬝ᵥ D (δ j) (W₁ j) v
    s * ((1+ξ*ρ) * GravityDensity.contractions δ (leviCivita δ g gi) g gi x y z +
      EinsteinFrame.potential a m l ρ + MetricGaugeTerm.contractions gi F p q r t) +
      α * ActionBoundary.kinetic δ W₁ u v (s • gi) +
      β * (u ⬝ᵥ ActionBoundary.second δ W₁ v (s • gi)) =
    EinsteinFrame.action δ g gi s a m l (y-z) (r-t) ξ ρ ((α-β) • M) F +
      β * ∑ i, δ i (u ⬝ᵥ flux δ W₁ v (s • gi) i) := by
  intro M
  have h : ActionBoundary.kinetic δ W₁ u v (s • gi) = FirstOrderAction.pair (s • gi) M := rfl
  rw [GravityDensity.reduce δ _ g gi hg hi,MetricGaugeTerm.reduce _ _ (inverse_symm g gi hg hi) hf,
    second_order,h,EinsteinFrame.action,EinsteinFrame.curvatureDensity,
    FirstOrderAction.pair_comm gi,FirstOrderAction.pair_smul,FirstOrderAction.pair_smul,
    FirstOrderAction.pair_comm M]
  ring

end Metric

section Polynomial
open MatterVertices Weyl ChiralRegulator ChargeTests
variable {n : ℕ} {q r : ℝ}
    {R : ChiralMeasure.Regulator} {B₁ B₂ : Background}
    (hn : 0 < n) (hi : ChiralRegulator.index B₁ ≠ ChiralRegulator.index B₂)
    (gaugeInv : ChiralMeasure.consistent R B₁ B₂ (copies n (family q r)))

include hn hi gaugeInv in
theorem family_charges : Consistent (family q r) :=
  (copies_iff hn _).mp (ChiralMeasure.gauge_anomaly_cancellation R B₁ B₂ _
    (copies_allowed (allowed q r) n) hi gaugeInv)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A : Type*} [AddCommGroup A] [StarAddMonoid A]
    (P : Word →₀ M) (evaluate : Word → M → A)

/-- Combine both orderings at each of the three Yukawa vertices.
The evaluation carries the corresponding index ordering and sign. -/
def vertex (i j : Weyl) (p m : ℕ) :=
  evaluate (mass i j p m) (P (mass i j p m)) + evaluate (mass j i p m) (P (mass j i p m))

def masses :=
  vertex P evaluate Q Weyl.U 1 0 + vertex P evaluate Q D 0 1 + vertex P evaluate L E 0 1

omit [Module ℂ M] [StarAddMonoid A] in
theorem three : sector P evaluate yukawa = masses P evaluate := by
  unfold sector yukawa masses vertex
  repeat' rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

include hn hi gaugeInv in
/-- MapID leading-gravity-matter-action. The equivalence allows
arbitrary zero coefficients. It classifies the grading, not the
numerical values of the free parameters. The second conclusion
evaluates every such polynomial in the same five sectors. -/
theorem leading_gravity_matter_action (zero : ∀ w, evaluate w 0 = 0)
    (real : ∀ w ∈ yukawa, evaluate (bar w) (P (bar w)) = star (evaluate w (P w))) :
    (leading q r P ↔ P.support ⊆ basis) ∧
    (leading q r P → P.sum evaluate =
       sector P evaluate gravity + sector P evaluate gauge + sector P evaluate matter +
         (sector P evaluate ActionBasis.scalar + sector P evaluate potential) +
         (masses P evaluate + star (masses P evaluate))) := by
  have hc := family_charges hn hi gaugeInv
  refine ⟨support hc P, fun h => ?_⟩
  rw [decompose P evaluate hc h zero real,three]

end Polynomial
end
end FromAxioms.LeadingAction
