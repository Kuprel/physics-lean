import FromAxioms.LeadingAction

/-!
# Lorentz tests on the leading action

A diagonal spin transformation acts on the two spinor coordinates
with weights z and 1/z, and on their conjugates with conjugate
weights. A nonzero matrix entry of an invariant tensor must have
the same character on each side. Two transformations already force
the separate slot parities. The alternating tensor test for a single
field strength does not assume a list of metric pairings.
-/
namespace FromAxioms.ActionCovariance
open ActionBasis SpinorContractions LeadingAction Complex
noncomputable section

theorem parity (a b c d : ℕ)
    (h : ∀ z : ℂ, z ≠ 0 → z^a * (star z)^c = z^b * (star z)^d) :
    Even (a+b) ∧ Even (c+d) := by
  have h₂ := congrArg norm (h 2 (by norm_num))
  simp only [norm_mul,norm_pow,norm_star,Complex.norm_ofNat,← pow_add] at h₂
  have eq : a+c = b+d := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective h₂
  have hi := h I I_ne_zero
  have aux (i j : ℕ) : Complex.I ^ i * (star I)^j =
      (-1 : ℂ)^j * Complex.I ^ (i+j) := by
    rw [Complex.star_def,conj_I,neg_eq_neg_one_mul I,mul_pow,pow_add]
    ring
  rw [aux,aux,eq] at hi
  have hc := mul_right_cancel₀ (pow_ne_zero (b+d) I_ne_zero) hi
  have hd : Even (c+d) := by
    apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp
    rw [pow_add,hc,← sq,← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
  exact ⟨by rw [Nat.even_iff] at hd ⊢; omega,hd⟩

/-- Each vector has one index of each kind. A curvature has four
vector indices and a field strength has two. -/
def balanced (w : Word) :=
  let v := w.deriv + 2*w.strength + 4*w.curvature
  ∃ a b c d : ℕ, w.left.length+v = a+b ∧ w.right.length+v = c+d ∧
    ∀ z : ℂ, z ≠ 0 → z^a * (star z)^c = z^b * (star z)^d

theorem balanced_iff (w : Word) : balanced w ↔ slots w := by
  simp only [balanced,slots,Nat.even_iff]
  constructor
  · rintro ⟨a,b,c,d,hl,hr,h⟩
    have hp := parity a b c d h
    rw [Nat.even_iff,Nat.even_iff] at hp
    omega
  · rintro ⟨hl,hr⟩
    let v := w.deriv + 2*w.strength + 4*w.curvature
    let i := (w.left.length+v)/2
    let j := (w.right.length+v)/2
    exact ⟨i,i,j,j,by unfold i v; omega,by unfold j v; omega,fun _ _ => rfl⟩

theorem alternating (T : Tensor) (h : lorentz T)
    (ha : ∀ x y u v, T x y u v = -T y x v u) (x y u v : V) : T x y u v = 0 := by
  have eq : T x y u v = T y x v u := by
    rw [(kinetic_iff _).mp h,(kinetic_iff _).mp h y x v u]
    unfold wedge
    ring
  linear_combination (ha x y u v)/2 + eq/2

def strength (w : Word) :=
  w.strength = 1 → w.curvature = 0 → w.deriv = 0 → w.left = [] → w.right = [] →
    ∃ T : Tensor, lorentz T ∧ (∀ x y u v, T x y u v = -T y x v u) ∧
      ∃ x y u v, T x y u v ≠ 0

theorem strength_iff (w : Word) : strength w ↔ traceTest w := by
  constructor
  · intro h f r d l k
    obtain ⟨T,ht,ha,x,y,u,v,hne⟩ := h f r d l k
    exact (hne (alternating T ht ha x y u v)).elim
  · intro h f r d l k
    obtain ⟨g,F,hg,hf,hne⟩ := h f r d l k
    exact (hne (MetricGaugeTerm.trace_zero g F hg hf)).elim

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (P : Word →₀ M)

def tests (q r : ℝ) :=
  (∀ w ∈ P.support, order w ∧ balanced w ∧ strength w) ∧
    ∀ θ : ℝ, (fun w => ChiralMeasure.rotation (charge q r w) θ • P w) = P

theorem reduction (q r : ℝ) : tests P q r ↔ leading q r P := by
  simp only [tests,balanced_iff,strength_iff,leading]

open ChiralRegulator ChargeTests Charges

/-- The Lorentz and gauge tests together give a finite list, for any
number of generations. Each coefficient can carry flavour indices. -/
theorem leading_gravity_matter_action {n : ℕ} {q r : ℝ}
    {R : ChiralMeasure.Regulator} {B₁ B₂ : Background}
    (hn : 0 < n) (hi : ChiralRegulator.index B₁ ≠ ChiralRegulator.index B₂)
    (invariant : ChiralMeasure.consistent R B₁ B₂ (copies n (family q r)))
    {A : Type*} [AddCommGroup A] [StarAddMonoid A] (evaluate : Word → M → A)
    (zero : ∀ w, evaluate w 0 = 0)
    (real : ∀ w ∈ yukawa, evaluate (bar w) (P (bar w)) = star (evaluate w (P w))) :
    (tests P q r ↔ P.support ⊆ basis) ∧
    (tests P q r → P.sum evaluate =
       sector P evaluate gravity + sector P evaluate gauge + sector P evaluate matter +
         (sector P evaluate scalar + sector P evaluate potential) +
         (masses P evaluate + star (masses P evaluate))) := by
  rw [reduction]
  exact LeadingAction.leading_gravity_matter_action hn hi invariant P evaluate zero real

end
end FromAxioms.ActionCovariance
