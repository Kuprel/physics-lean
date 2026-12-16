import FromAxioms.WaldEntropy

/-!
# Metric and connection variables for the area law

Insert the first-order density v f(gⁱʲ Ricᵢⱼ) into the Noether calculation,
where v is the metric volume density and x⁰ = ct. Vary the inverse metric
and connection independently. The connection derivative has a partial
from each factor of ΓΓ in the curvature. We use the unconstrained
connection, with all components varied, on a metric background.
-/

namespace FromAxioms.PalatiniDensity
noncomputable section
open BifurcationCharge CovariantDensity NoetherPotential CurvatureDensity GravityCharge
open scoped Real

abbrev Component := Index × Index
abbrev Form (A : Type*) := Matrix Index Index A

structure Patch (A : Type*) [CommRing A] [Algebra ℝ A] where
  D : Chart 4 A
  g : Form A
  gi : Form A
  v : A
  Γ : Index → Form A
  ξ : Vec 4 A
  ev : A →ₐ[ℝ] ℝ

variable {A : Type*} [CommRing A] [Algebra ℝ A] (p : Patch A)

/-- A local metric frame at the event. -/
structure Adapted : Prop where
  inverse : p.g * p.gi = 1
  symmetric : p.g.transpose = p.g
  volume : p.ev p.v = 1
  frame : p.gi.map p.ev = Horizon.eta

def r := Curvature.scalar p.D.d p.Γ p.gi

variable (G c Λ α : ℝ)

def lagrangian :=
  p.v * algebraMap ℝ A (c^3 / (16*π*G)) *
    (r p - algebraMap ℝ A (2*Λ) + algebraMap ℝ A α * r p ^ 2)

def prefactor :=
  p.v * algebraMap ℝ A (c^3 / (16*π*G)) * (1 + algebraMap ℝ A (2*α) * r p)

def K : Riem 4 A := fun a b i j => if i = a then prefactor p G c α * p.gi j b else 0

def P (a b i j : Index) := K p G c α a b i j - K p G c α b a i j

/-- Partial derivative from the two undifferentiated connection factors. -/
def N : Conn 4 A := fun s =>
  let (b,i,j) := s
  ∑ a, ∑ l, (P p G c α b a i l * p.Γ a j l + P p G c α a b l j * p.Γ a l i)

def metricLie (ξ : Vec 4 A) (s : Component) :=
  ∑ a, (p.D.d a (p.gi s.1 s.2) * ξ a - p.gi a s.2 * p.D.d a (ξ s.1) -
    p.gi s.1 a * p.D.d a (ξ s.2))

def theory : Theory 4 Component A where
  L := lagrangian p G c Λ α
  Γ := fun s => p.Γ s.1 s.2.1 s.2.2
  tensor := ⟨fun s => prefactor p G c α * Curvature.ricci p.D.d p.Γ s.1 s.2 -
    algebraMap ℝ A (1/2) * lagrangian p G c Λ α * p.g s.1 s.2, 0⟩
  N := N p G c α
  K := K p G c α
  tensorLie := metricLie p

def event : Event Component A := ⟨p.D,theory p G c Λ α,p.ξ,p.ev⟩

theorem tensorial : Tensorial p.D (theory p G c Λ α) := by
  intro s
  simp only [theory,metricLie]
  apply First.sum
  intro a
  exact ((First.mul _ (First.value _ a)).sub (First.mul _ (First.partialD _ s.1 a))).sub
    (First.mul _ (First.partialD _ s.2 a))

theorem evaluate (h : Adapted p) :
    p.ev (lagrangian p G c Λ α) = density G c Λ α (event p G c Λ α).R := by
  have he : scalar (event p G c Λ α).R = p.ev (r p) :=
    scalar_at (event p G c Λ α) p.gi h.frame
  rw [density,he,action]
  simp only [lagrangian,map_mul,map_add,map_sub,map_pow,AlgHom.commutes,h.volume,
    Algebra.algebraMap_self_apply,one_mul]

theorem momentum (h : Adapted p) :
    (event p G c Λ α).momentum =
      coefficient (CurvatureDensity.slope G c α (scalar (event p G c Λ α).R)) := by
  have he : scalar (event p G c Λ α).R = p.ev (r p) :=
    scalar_at (event p G c Λ α) p.gi h.frame
  have hg (i j : Index) : p.ev (p.gi i j) = if i = j then sign j else 0 := by
    change p.gi.map p.ev i j = _
    rw [h.frame]
    fin_cases i <;> fin_cases j <;> norm_num [Horizon.eta,sign]
  funext a b i j
  rw [he]
  change p.ev (K p G c α a b i j) = _
  simp only [K,coefficient,prefactor,CurvatureDensity.slope,map_mul,map_add,apply_ite p.ev,map_zero,map_one,
    AlgHom.commutes,h.volume,Algebra.algebraMap_self_apply,hg,one_mul,mul_ite,mul_zero]

/-- Evaluate the derivative for this action without supplying an independent
curvature momentum or a hypothesis on the entropy. -/
theorem gradient (h : Adapted p) :
    Gradient (density G c Λ α) (event p G c Λ α).R (event p G c Λ α).momentum := by
  rw [momentum p G c Λ α h]
  exact differential G c Λ α _

structure Solution (κ : ℝ) : Prop extends Adapted p where
  fixed : (event p G c Λ α).Fixed κ
  field : (theory p G c Λ α).OnShell p.D
  covariant : (theory p G c Λ α).Covariant p.D

theorem stationary {κ : ℝ} (h : Solution p G c Λ α κ) :
    (event p G c Λ α).Stationary κ :=
  ⟨h.fixed,h.covariant,h.field,tensorial p G c Λ α⟩

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {F : X → Patch A} {G c Λ α κ ℏ kB : ℝ}

theorem black_hole_area_entropy (hk : κ ≠ 0) (hg : 0 < G) (hc : 0 < c) (hh : 0 < ℏ)
    (h : ∀ᵐ x ∂μ, Solution (F x) G c Λ 0 κ) :
    WaldEntropy.entropy μ (fun x => event (F x) G c Λ 0) ℏ kB κ =
      kB * WaldEntropy.area μ / (4 * (G * ℏ / c^3)) :=
  WaldEntropy.einstein hk hg hc hh (h.mono fun _ hs => stationary _ _ _ _ _ hs)
    (h.mono fun _ hs => gradient _ _ _ _ _ hs.toAdapted)

theorem quadratic (hk : κ ≠ 0) (hg : 0 < G) (hc : 0 < c) (hh : 0 < ℏ)
    (h : ∀ᵐ x ∂μ, Solution (F x) G c Λ α κ)
    (hi : Integrable (fun x => (F x).ev (r (F x))) μ) :
    WaldEntropy.entropy μ (fun x => event (F x) G c Λ α) ℏ kB κ =
      kB * (WaldEntropy.area μ + 2*α * ∫ x, (F x).ev (r (F x)) ∂μ) /
        (4 * (G * ℏ / c^3)) := by
  have e : (fun x => scalar (event (F x) G c Λ α).R) =ᵐ[μ]
      fun x => (F x).ev (r (F x)) :=
    h.mono fun x hx => scalar_at (event (F x) G c Λ α) (F x).gi hx.frame
  rw [← integral_congr_ae e]
  exact WaldEntropy.curvature_squared hk hg hc hh (h.mono fun _ hs => stationary _ _ _ _ _ hs)
    (h.mono fun _ hs => gradient _ _ _ _ _ hs.toAdapted) (hi.congr e.symm)

end
end FromAxioms.PalatiniDensity
