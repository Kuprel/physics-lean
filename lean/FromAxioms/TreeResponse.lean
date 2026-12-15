import FromAxioms.PhysicalInputs
import FromAxioms.PremiseLinks

/-!
# Tree response of a linearly driven field

Use the free inverse G and one linear perturbation V. Write the formal
Dyson equation for the amputated response as T = x V (1 + G T).
The multiplication is composition and need not commute. The two possible
orders of two different incident waves follow from coefficient extraction.
This is a tree calculation in a specified background, with no convergence
or loop expansion assumed.
-/
namespace FromAxioms.TreeResponse
noncomputable section

section Series
open PowerSeries
variable {R : Type*} [Ring R]

def Dyson (V G : R) (T : PowerSeries R) : Prop :=
  T = (C V * (1 + C G * T)) * X

def series (V G : R) : PowerSeries R :=
  PowerSeries.mk fun n => Nat.casesOn n 0 (fun j => (V * G)^j * V)

theorem solution (V G : R) : Dyson V G (series V G) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [coeff_zero_mul_X, series, coeff_mk]; rfl
  | succ n =>
    rw [coeff_succ_mul_X, coeff_C_mul, map_add, coeff_C_mul, series, coeff_mk, coeff_mk]
    cases n with
    | zero => simp
    | succ n => simp [pow_succ', mul_assoc]

theorem unique {V G : R} {T : PowerSeries R} (h : Dyson V G T) : T = series V G := by
  apply PowerSeries.ext
  intro n
  induction n with
  | zero =>
    rw [show T = _ from h, show series V G = _ from solution V G,
      coeff_zero_mul_X, coeff_zero_mul_X]
  | succ n ih =>
    rw [show T = _ from h, show series V G = _ from solution V G,
      coeff_succ_mul_X, coeff_succ_mul_X, coeff_C_mul, coeff_C_mul, map_add, map_add,
      coeff_C_mul, coeff_C_mul, ih]

/-- Extract the mixed quadratic term by polarization. -/
def mixed (T : R → PowerSeries R) (A B : R) :=
  coeff 2 (T (A + B)) - coeff 2 (T A) - coeff 2 (T B)

theorem orderings (T : R → PowerSeries R) (G : R) (h : ∀ V, Dyson V G (T V)) (A B : R) :
    mixed T A B = B * G * A + A * G * B := by
  have c (V : R) : coeff 2 (T V) = V * G * V := by
    rw [unique (h V), series, coeff_mk]
    change (V * G)^1 * V = _
    rw [pow_one]
  rw [mixed, c, c, c, add_mul, add_mul, mul_add, mul_add]
  abel

end Series

open Forces QEDScattering

/-- Static electric field energy at fixed Fourier charge. A field with
wave number k owes charge k·E by Gauss' law. -/
def cost (E : Four) := (E ⬝ᵥ E) / 2

def ground (k : Four) (q : ℝ) :=
  sInf {u : ℝ | ∃ E : Four, k ⬝ᵥ E = q ∧ u = cost E}

def interaction (q₁ q₂ : ℝ) (k : Four) :=
  ground k (q₁ + q₂) - ground k q₁ - ground k q₂

theorem ground_energy (k : Four) (q : ℝ) (hk : k ⬝ᵥ k ≠ 0) :
    ground k q = q^2 / (2 * (k ⬝ᵥ k)) := by
  let a := q / (k ⬝ᵥ k)
  have hmin : IsLeast {u : ℝ | ∃ E : Four, k ⬝ᵥ E = q ∧ u = cost E}
      (q^2 / (2 * (k ⬝ᵥ k))) := by
    constructor
    · refine ⟨a • k, ?_, ?_⟩
      · rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hk]
      · rw [cost, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        unfold a
        field_simp
    · rintro _ ⟨E, hE, rfl⟩
      have h : 0 ≤ (E - a • k) ⬝ᵥ (E - a • k) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm E k, hE] at h
      have ha : a * (k ⬝ᵥ k) = q := div_mul_cancel₀ _ hk
      rw [ha] at h
      rw [cost, show q^2 / (2 * (k ⬝ᵥ k)) = a * q / 2 by unfold a; field_simp]
      linarith
  exact hmin.csInf_eq

/-- Derive the exact OnePhoton predicate by minimizing the electric
energy and subtracting the two self energies. No exchange sign is input. -/
theorem one_photon (ξ q₁ q₂ : ℝ) : PhysicalInputs.OnePhoton (interaction q₁ q₂) ξ q₁ q₂ := by
  intro k h₀ hk
  have he : k ⬝ᵥ k = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_four, h₀, sq]
  have hn : k ⬝ᵥ k ≠ 0 := by
    rw [ksq_eq, h₀] at hk
    simpa [he, sq] using hk
  rw [interaction, ground_energy _ _ hn, ground_energy _ _ hn, ground_energy _ _ hn,
    static_exchange _ _ _ _ h₀, ← he]
  field_simp
  ring


section Scalar
open PremiseLinks
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-- The two differentiated factors in the scalar kinetic action see the
same background. The term quadratic in the background is kept. -/
def coupled (e m : ℝ) (p p' a : V) (t : ℝ) :=
  B (p + (t * e) • a) (p' + (t * e) • a) + m^2

theorem minimal_scalar (hB : ∀ a b, B a b = B b a) (e m : ℝ) (p p' a : V) :
    HasDerivAt (coupled B e m p p' a) (scalarVertex B e p p' a) 0 := by
  have h (t : ℝ) : coupled B e m p p' a t =
      B p p' + m^2 + t * scalarVertex B e p p' a + t^2 * (e^2 * B a a) := by
    simp only [coupled, scalarVertex, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hB a p']
    ring
  have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const (scalarVertex B e p p' a)).const_add
      (B p p' + m^2)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (e^2 * B a a))
  rw [funext h]
  simpa using! hd

/-- Vary the inverse metric in the free scalar action. A trace-free
direction leaves the volume factor stationary to first order. -/
def inMetric (ε : LinearMap.BilinForm ℝ V) (ρ : ℝ → ℝ) (g m : ℝ) (p p' : V) (t : ℝ) :=
  ρ t * ((B + (2 * g * t) • ε) p p' + m^2)

theorem metric_scalar (ε : LinearMap.BilinForm ℝ V) (hε : ∀ x y, ε x y = ε y x)
    (ρ : ℝ → ℝ) (hρ : ρ 0 = 1) (hd : HasDerivAt ρ 0 0) (g m : ℝ) (p p' : V) :
    HasDerivAt (inMetric B ε ρ g m p p') (gravitonVertex g ε p p') 0 := by
  have h := hd.mul (((((hasDerivAt_id' (0 : ℝ)).const_mul (2*g)).mul_const
    (ε p p')).const_add (B p p')).add_const (m^2))
  convert h using 1 <;> try rfl
  simp only [gravitonVertex, hρ, hε p p']
  ring

theorem inverse_scalar (m : ℝ) (p : V) (hp : B p p + m^2 ≠ 0) (x : ℝ) :
    (B p p + m^2) * x = 1 ↔ x = propagator B m p := by
  rw [propagator, eq_div_iff hp, mul_comm]

/-- The source-free Maxwell symbol implies both kinematic conditions
on a mode with nonzero field strength (polarization not pure gauge). -/
theorem photon (q a : V) (h : B q q • a = B q a • q) (hn : ¬ ∃ t : ℝ, a = t • q)
    (hq : q ≠ 0) : MasslessTransverse B q a := by
  have he : B q q = 0 := by
    by_contra hh
    apply hn
    exact ⟨(B q q)⁻¹ * B q a, by rw [mul_smul, ← h, inv_smul_smul₀ hh]⟩
  rw [he, zero_smul, eq_comm, smul_eq_zero] at h
  exact ⟨he, h.resolve_right hq⟩

theorem emitted (hB : ∀ a b, B a b = B b a) (p q a : V) (m e : ℝ)
    (hp : B p p = -m^2) (h : B q q • a = B q a • q) (hn : ¬ ∃ t : ℝ, a = t • q)
    (hq : q ≠ 0) (hoff : B (p+q) (p+q) + m^2 ≠ 0) {x : ℝ}
    (hx : (B (p+q) (p+q) + m^2) * x = 1) :
    deriv (coupled B e m p (p+q) a) 0 * x = e * (B p a / B p q) := by
  rw [(minimal_scalar B hB _ _ _ _ _).deriv, (inverse_scalar B _ _ hoff _).mp hx]
  exact soft_factor_from_vertex B hB p q a m e hp (photon B q a h hn hq)
end Scalar

end
end FromAxioms.TreeResponse
