import FromAxioms.LeadingOperators
import FromAxioms.ChiralMeasure

/-!
# The leading operator list for one Higgs doublet

A word records species and conjugation, with no bound on the lengths
of the fermion lists. Flavour tensors are coefficients. Work with first
covariant derivatives on matter after integrations by parts. Count
a field strength as one derivative and curvature as two. We use the
metric sector without orientation tensors.

Contracting Lorentz spinor indices in pairs requires even numbers
of dotted and undotted slots independently. A covariant derivative
carries one of each. Field strengths and curvature add even numbers.
Hypercharge invariance will be imposed on a whole finite polynomial.
-/
namespace FromAxioms.ActionBasis
open Charges MatterVertices Weyl Matrix FirstOrderAction
noncomputable section

structure Word where
  left : List Weyl
  right : List Weyl
  phi : ℕ
  dual : ℕ
  deriv : ℕ
  strength : ℕ
  curvature : ℕ
  deriving DecidableEq

def charge (q e : ℝ) (w : Word) : ℝ :=
  (w.left.map (y q e)).sum - (w.right.map (y q e)).sum + ((w.phi:ℝ)-w.dual)/2

def order (w : Word) : Prop :=
  w.deriv ≤ w.left.length + w.right.length + w.phi + w.dual ∧
  w.deriv + w.strength + 2*w.curvature ≤ 2 ∧
  3*(w.left.length+w.right.length) + 2*(w.phi+w.dual+w.deriv) +
    4*(w.strength+w.curvature) ≤ 8

def slots (w : Word) : Prop :=
  Even (w.left.length + w.deriv) ∧ Even (w.right.length + w.deriv)

/-- If only the two antisymmetric indices remain, the only metric
contraction is the trace. A supported word must have nonzero value
for some choice of the tensors. -/
def traceTest (w : Word) : Prop :=
  w.strength = 1 → w.curvature = 0 → w.deriv = 0 → w.left = [] → w.right = [] →
    ∃ gi F : Mat 4 ℂ, giᵀ = gi ∧ Fᵀ = -F ∧ pair gi F ≠ 0

def admissible (q e : ℝ) (w : Word) : Prop :=
  order w ∧ slots w ∧ traceTest w ∧ charge q e w = 0

def boson (p d f r : ℕ) : Word := ⟨[],[],p,p,d,f,r⟩
def kinetic (i : Weyl) : Word := ⟨[i],[i],0,0,1,0,0⟩
def mass (i j : Weyl) (p m : ℕ) : Word := ⟨[i,j],[],p,m,0,0,0⟩
def bar (w : Word) : Word :=
  ⟨w.right,w.left,w.dual,w.phi,w.deriv,w.strength,w.curvature⟩

def potential : Finset Word := {boson 0 0 0 0,boson 1 0 0 0,boson 2 0 0 0}
def gravity : Finset Word := {boson 0 0 0 1,boson 1 0 0 1}
def gauge : Finset Word := {boson 0 0 2 0}
def scalar : Finset Word := {boson 1 2 0 0}
def matter : Finset Word := {kinetic Q, kinetic U, kinetic D, kinetic L, kinetic E}
def yukawa : Finset Word :=
  {mass Q U 1 0, mass U Q 1 0, mass Q D 0 1, mass D Q 0 1, mass L E 0 1, mass E L 0 1}

def bosons := potential ∪ gravity ∪ gauge ∪ scalar
def basis := bosons ∪ matter ∪ yukawa ∪ yukawa.image bar

theorem count : basis.card = 24 := by decide

private theorem length_two {l : List Weyl} (h : l.length = 2) : ∃ i j, l = [i,j] := by
  rcases l with _|⟨i,t⟩
  · simp at h
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (by simpa using h : t.length = 1)
  exact ⟨i,j,rfl⟩

private theorem only_bosons {q e : ℝ} {p m d f r : ℕ}
    (h : admissible q e ⟨[],[],p,m,d,f,r⟩) : (⟨[],[],p,m,d,f,r⟩ : Word) ∈ bosons := by
  obtain ⟨ho,hs,ht,hy⟩ := h
  have hp : p = m := by
    simpa [charge,sub_eq_zero] using hy
  subst m
  simp only [order,slots,List.length_nil,zero_add,Nat.even_iff] at ho hs
  have hf : f ≠ 1 := by
    intro he
    obtain ⟨gi,F,hg,ha,hn⟩ := ht he (by dsimp; omega) (by dsimp; omega) rfl rfl
    exact hn (MetricGaugeTerm.trace_zero gi F hg ha)
  simp [bosons,gravity,gauge,scalar,potential,boson]
  omega

private theorem only_mass {q e : ℝ} (hc : Consistent (family q e)) (i j : Weyl)
    {p m : ℕ} (h : p+m ≤ 1) (hz : y q e i + y q e j + ((p:ℝ)-m)/2 = 0) :
    mass i j p m ∈ yukawa := by
  rcases (show (p=0 ∧ m=0) ∨ (p=1 ∧ m=0) ∨ (p=0 ∧ m=1) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hh := (pairs hc i j none).mp (by simpa [scalarY] using hz)
    simp [oriented] at hh
  · have hh := (pairs hc i j (some .direct)).mp (by
      simpa [scalarY,HiggsTerms.charge] using hz)
    simp [oriented] at hh
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · have hh := (pairs hc i j (some .conjugate)).mp (by
      norm_num [scalarY,HiggsTerms.charge] at hz ⊢
      linarith)
    simp [oriented] at hh
    rcases hh with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem complete {q e : ℝ} (hc : Consistent (family q e)) (w : Word)
    (h : admissible q e w) : w ∈ basis := by
  rcases w with ⟨l,r,p,m,d,f,c⟩
  have ho := h.1
  have hs := h.2.1
  have hy := h.2.2.2
  simp only [order,slots,Nat.even_iff] at ho hs
  simp only [basis,Finset.mem_union]
  rcases (show (l.length = 0 ∧ r.length = 0) ∨
      (l.length = 1 ∧ r.length = 1 ∧ d = 1 ∧ p = 0 ∧ m = 0 ∧ f = 0 ∧ c = 0) ∨
      (l.length = 2 ∧ r.length = 0 ∧ d = 0 ∧ f = 0 ∧ c = 0 ∧ p+m ≤ 1) ∨
      (l.length = 0 ∧ r.length = 2 ∧ d = 0 ∧ f = 0 ∧ c = 0 ∧ p+m ≤ 1) by omega) with
    ⟨hl,hr⟩|⟨hl,hr,rfl,rfl,rfl,rfl,rfl⟩|⟨hl,hr,rfl,rfl,rfl,hpm⟩|⟨hl,hr,rfl,rfl,rfl,hpm⟩
  · obtain rfl := List.length_eq_zero_iff.mp hl
    obtain rfl := List.length_eq_zero_iff.mp hr
    exact .inl (.inl (.inl (only_bosons h)))
  · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hr
    simp [charge] at hy
    have he := (LeadingOperators.kinetic hc j i).mp (by linarith)
    subst j
    left; left; right
    change kinetic i ∈ matter
    cases i <;> decide
  · obtain ⟨i,j,rfl⟩ := length_two hl
    obtain rfl := List.length_eq_zero_iff.mp hr
    exact .inl (.inr (only_mass hc i j hpm (by simpa [charge] using hy)))
  · obtain rfl := List.length_eq_zero_iff.mp hl
    obtain ⟨i,j,rfl⟩ := length_two hr
    simp [charge] at hy
    right
    exact Finset.mem_image.mpr ⟨mass i j m p,only_mass hc i j (by omega) (by linarith),rfl⟩

private theorem bar_ok {q e : ℝ} {w : Word} (h : admissible q e w) :
    admissible q e (bar w) := by
  obtain ⟨ho,hs,ht,hy⟩ := h
  refine ⟨?_,⟨hs.2,hs.1⟩,fun a b c l r => ht a b c r l,?_⟩
  · simp only [bar,order] at ho ⊢
    omega
  · simp only [bar,charge] at hy ⊢
    linarith

private theorem yukawa_ok {q e : ℝ} (hc : Consistent (family q e)) (w : Word)
    (h : w ∈ yukawa) : admissible q e w := by
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp hc
  simp only [yukawa,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [admissible,order,traceTest,slots,Nat.even_iff,charge,mass,y,
      HiggsTerms.left,HiggsTerms.right,down,neutrino]

theorem classification {q e : ℝ} (hc : Consistent (family q e)) (w : Word) :
    admissible q e w ↔ w ∈ basis := by
  refine ⟨complete hc w,?_⟩
  simp only [basis,Finset.mem_union]
  rintro (((h|h)|h)|h)
  · simp only [bosons,gravity,gauge,scalar,potential,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with ((((rfl|rfl|rfl)|(rfl|rfl))|rfl)|rfl) <;>
      norm_num [admissible,order,traceTest,slots,Nat.even_iff,charge,boson]
  · simp only [matter,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [admissible,order,traceTest,slots,Nat.even_iff,charge,kinetic]
  · exact yukawa_ok hc w h
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact bar_ok (yukawa_ok hc v hv)

section Polynomial

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A hypercharge rotation acts diagonally on the species grading.
Coefficients may be arbitrary flavour and contraction tensors. -/
def leading (q e : ℝ) (P : Word →₀ M) :=
  (∀ w ∈ P.support, order w ∧ slots w ∧ traceTest w) ∧
  ∀ θ : ℝ, (fun w => ChiralMeasure.rotation (charge q e w) θ • P w) = P

theorem support {q e : ℝ} (hc : Consistent (family q e)) (P : Word →₀ M) :
    leading q e P ↔ P.support ⊆ basis := by
  constructor
  · rintro ⟨ok,inv⟩ w hw
    obtain ⟨ho,hs,ht⟩ := ok w hw
    refine (classification hc w).mp ⟨ho,hs,ht,?_⟩
    have h (θ : ℝ) : ChiralMeasure.rotation (charge q e w) θ = 1 := by
      apply smul_left_injective ℂ (Finsupp.mem_support_iff.mp hw)
      simpa only [one_smul] using congrFun (inv θ) w
    by_contra hq
    have hh := h (Real.pi / charge q e w)
    rw [ChiralMeasure.rotation,Complex.ofReal_div,mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq),mul_comm,Complex.exp_pi_mul_I] at hh
    norm_num at hh
  · intro h
    have hm (w) (hw : w ∈ P.support) := (classification hc w).mpr (h hw)
    refine ⟨fun w hw => ⟨(hm w hw).1,(hm w hw).2.1,(hm w hw).2.2.1⟩,?_⟩
    intro θ
    funext w
    by_cases hw : w ∈ P.support
    · simp [(hm w hw).2.2.2,ChiralMeasure.rotation]
    · simp [Finsupp.notMem_support_iff.mp hw]

variable {A : Type*} [AddCommGroup A] [StarAddMonoid A]
    (P : Word →₀ M) (evaluate : Word → M → A)

def sector (s : Finset Word) := ∑ w ∈ s, evaluate w (P w)

/-- The five sectors, including the Hermitian conjugate terms. The
evaluation can include spacetime integration and summation over any
finite number of generations. -/
theorem decompose {q e : ℝ} (hc : Consistent (family q e)) (h : leading q e P)
    (zero : ∀ w, evaluate w 0 = 0)
    (real : ∀ w ∈ yukawa, evaluate (bar w) (P (bar w)) = star (evaluate w (P w))) :
    P.sum evaluate =
      sector P evaluate gravity + sector P evaluate gauge + sector P evaluate matter +
        (sector P evaluate scalar + sector P evaluate potential) +
        (sector P evaluate yukawa + star (sector P evaluate yukawa)) := by
  have hx : sector P evaluate (yukawa.image bar) = star (sector P evaluate yukawa) := by
    have hi : Function.Injective bar := Function.LeftInverse.injective
      (g := bar) (f := bar) (by intro w; rfl)
    unfold sector
    rw [Finset.sum_image hi.injOn,star_sum]
    exact Finset.sum_congr rfl real
  rw [P.sum_of_support_subset ((support hc P).mp h) evaluate (fun w _ => zero w)]
  change sector P evaluate basis = _
  rw [← hx]
  unfold sector basis bosons
  rw [Finset.sum_union (by decide),Finset.sum_union (by decide),
    Finset.sum_union (by decide),Finset.sum_union (by decide),
    Finset.sum_union (by decide),Finset.sum_union (by decide)]
  abel

end Polynomial
end
end FromAxioms.ActionBasis
