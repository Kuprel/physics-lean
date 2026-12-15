import FromAxioms.AnomalyTraces
import FromAxioms.Links

/-!
# Charge conservation tests and the chiral trace

We separate three inputs. Spin-one soft invariance forces zero charge
defect in each process. Spin-two invariance fixes the species dependence
of the mixed gravitational term. The microscopic identification of the
defect with the cubic and gravitational traces is the quantum anomaly
calculation, still an input here. A separate trace selection rule works
also for nondiagonal charged generators.
-/
namespace FromAxioms.WardTraces
open Charges AnomalyTraces Matrix Filter Topology
noncomputable section

/-- A gravitational weight per species, before imposing universality. -/
def response (l : List Kind) (g : Kind → ℝ) (a b u t r : ℝ) :=
  (l.map fun k => weights k (fun x => x^3 + (g k)^2 * r * x) a b u t).sum

/-- External data for a nondegenerate spin-one soft test. -/
structure Probe where
  N : ℕ
  w : Fin N → ℂ
  p : Fin N → Fin 4 → ℂ
  q : Fin 4 → ℂ
  e : Fin 4 → ℂ
  regular : ∀ i, HigherSpin.mink (p i) q ≠ 0

def phase (z : ℂ) (t : ℝ) : ℂ := Complex.exp (Complex.I * z * t)

/-- Matching is an equality of phases on a neighborhood of the identity.
The external weights are fixed independently of the internal multiplets. -/
theorem defect (P : Probe) (d : ℝ)
    (h : HigherSpin.Invariant 1 P.w P.p P.q P.e)
    (hm : phase (∑ i, P.w i) =ᶠ[nhds (0 : ℝ)] phase d) : d = 0 := by
  have he := (HigherSpin.spin_one_charge_conservation P.w P.p P.q P.e P.regular).mp h
  rw [he] at hm
  have hc (z : ℂ) : HasDerivAt (phase z) (Complex.I * z) 0 := by
    unfold phase
    simpa using! ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (Complex.I * z)).cexp
  have hh := (hc d).unique ((hc 0).congr_of_eventuallyEq hm.symm)
  simpa using hh

theorem universal (l : List Kind) (g : Kind → ℝ) {g₀ E₀ : ℝ}
    (E k θ : Kind → ℝ) (h₀ : 0 < E₀) (hE : ∀ i ∈ l, 0 < E i)
    (hk : ∀ i ∈ l, k i ≠ 0) (hθ : ∀ i ∈ l, Real.sin (θ i) ≠ 0)
    (h : ∀ i ∈ l, HigherSpin.Invariant 2 (HigherSpin.weights (g i) g₀)
      (HigherSpin.momenta (E i) E₀ (k i) (θ i)) HigherSpin.qUp HigherSpin.pol)
    (a b u t r : ℝ) :
    response l g a b u t r = anomaly l a b u t (g₀^2 * r) := by
  unfold response anomaly
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have he := (HigherSpin.spin_two_equivalence_principle _ _ _ _ _ _
    (hE i hi) h₀ (hk i hi) (hθ i hi)).mp (h i hi)
  rw [show g i = g₀ by exact_mod_cast he]

theorem cancellation (l : List Kind) (hl : Allowed l) (g : Kind → ℝ) {g₀ E₀ : ℝ}
    (hg : g₀ ≠ 0) (E k θ : Kind → ℝ) (h₀ : 0 < E₀) (hE : ∀ i ∈ l, 0 < E i)
    (hk : ∀ i ∈ l, k i ≠ 0) (hθ : ∀ i ∈ l, Real.sin (θ i) ≠ 0)
    (h : ∀ i ∈ l, HigherSpin.Invariant 2 (HigherSpin.weights (g i) g₀)
      (HigherSpin.momenta (E i) E₀ (k i) (θ i)) HigherSpin.qUp HigherSpin.pol)
    (test : ℝ → ℝ → ℝ → ℝ → ℝ → Probe)
    (inv : ∀ a b u t r, let P := test a b u t r
      HigherSpin.Invariant 1 P.w P.p P.q P.e)
    (matchPhase : ∀ a b u t r, let P := test a b u t r
      phase (∑ i, P.w i) =ᶠ[nhds (0 : ℝ)] phase (response l g a b u t r)) :
    Consistent l := by
  apply And.right ((cancel_iff l hl).mp ?_)
  intro a b u t r
  have hz := defect _ _ (inv a b u t (r/g₀^2)) (matchPhase a b u t (r/g₀^2))
  rw [universal l g E k θ h₀ hE hk hθ h,mul_div_cancel₀ _ (pow_ne_zero 2 hg)] at hz
  exact hz

section Selection
variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem bracket_product (D X Y : Matrix K K ℂ) {a b : ℂ}
    (hx : D * X - X * D = a • X) (hy : D * Y - Y * D = b • Y) :
    D * (X * Y) - (X * Y) * D = (a+b) • (X*Y) := by
  rw [add_smul,← smul_mul_assoc,← mul_smul_comm,← hx,← hy]
  noncomm_ring

/-- In a cubic trace the three charges of the generators must sum to
zero. The commutator law is deduced from the absorption processes. -/
theorem selection {V N : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (p : Fin 3 → V) (q : V)
    (hq : ∀ n, B (p n) q ≠ 0) (T : N → Matrix K K ℂ) (h : N) (lam : K → ℝ)
    (hT : T h = Matrix.diagonal fun i => (lam i : ℂ)) (e : N → ℝ)
    (frames : ∀ (a : N) (i j : K) (ε : V) (c : ℝ),
      T a i j * (Forces.soft1 B ![-1, -1, 1] ![lam j, e a, lam i] p q (ε + c • q) : ℂ)
        = T a i j * (Forces.soft1 B ![-1, -1, 1] ![lam j, e a, lam i] p q ε : ℂ))
    (a b c : N) (hne : e a + e b + e c ≠ 0) :
    (T a * T b * T c).trace = 0 := by
  have hc := Links.definite_charge_commutator B p q hq T h lam hT e frames
  have he := bracket_product _ _ _ (bracket_product _ _ _ (hc a) (hc b)) (hc c)
  have ht := congrArg Matrix.trace he
  rw [trace_sub,trace_mul_comm,sub_self,trace_smul,smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by exact_mod_cast hne)

end Selection
end
end FromAxioms.WardTraces

