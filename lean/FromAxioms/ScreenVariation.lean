import FromAxioms.ScreenDeadline
import FromAxioms.NormalCoordinates

/-!
# Second variation along a null normal

Take any smooth variation σ(u,z,t) of the ray with coordinate fields
X = (1-t/L)eᵢ and Z = ℓ on the central curve, in a parallel frame.
At z = 0 its initial points lie on the source and its final point
is fixed. The acceleration W = ∇ᵤX is arbitrary in the interior.
Differentiate g(X,k) = 0 at the source to find its boundary term.
The contracted curvature commutator supplies the tidal term.
-/
namespace FromAxioms.NullVariation
open Set Filter Topology HorizonCuts CausalPatches
noncomputable section
variable {M : Type*} {I : M → M → Prop} {s : Set M} {q : M}
    {i : Fin 2} {a L : ℝ} {κ : ℝ → ℝ}

def g (v w : Direction) := v.w ⬝ᵥ w.w - v.a*w.b - v.b*w.a

def transverse (i : Fin 2) (c : ℝ) : Direction := ⟨0,0,Pi.single i c⟩

/-- These are the connection identities at the central segment and
the interpretation of the pulled-back metric on nearby curves.
The shape and curvature entries are a = g(∇ᵢk,eᵢ), κ = R(eᵢ,k,eᵢ,k).
The mixed commutator is paired with k, giving the minus sign. -/
structure Variation (I : M → M → Prop) (s : Set M) (q : M)
    (i : Fin 2) (a L : ℝ) (κ : ℝ → ℝ) where
  C : Coefficients (Icc (0:ℝ) L)
  σ : ℝ → ℝ → ℝ → M
  initial : ∀ᶠ u in 𝓝 (0:ℝ), σ u 0 0 ∈ s
  final : ∀ᶠ u in 𝓝 (0:ℝ), σ u 0 L = q
  future : ∀ Z U : ℝ → ℝ, (∀ t ∈ Icc 0 L, HasDerivAt Z (U t) t) →
    ContinuousOn U (Icc 0 L) → ∀ᶠ u in 𝓝[>] (0:ℝ),
      (∀ t : Icc (0:ℝ) L, C.speed u (Z t) (U t) t < 0) →
        I (σ u (u^2*Z 0) 0) (σ u (u^2*Z L) L)
  DuT : ℝ → Direction
  DuDuT : ℝ → Direction
  DuDtX : ℝ → Direction
  W : ℝ → Direction
  DtW : ℝ → Direction
  torsion : ∀ t ∈ Icc 0 L, DuT t = transverse i (-(1/L))
  commute : ∀ t ∈ Icc 0 L, DuDuT t = DuDtX t
  curvature : ∀ t ∈ Icc 0 L, g (DuDtX t) (k 1) - g (DtW t) (k 1) = -(1-t/L)^2*κ t
  parallel : ∀ t ∈ Icc 0 L, HasDerivAt (fun r => g (W r) (k 1)) (g (DtW t) (k 1)) t
  regular : ContinuousOn (fun t => g (DtW t) (k 1)) (Icc 0 L)
  fixed : W L = k 0
  sourcePair : ℝ → ℝ
  orthogonal : sourcePair =ᶠ[𝓝 0] fun _ => 0
  sourceMetric : HasDerivAt sourcePair (a + g (W 0) (k 1)) 0
  null : ∀ t, C.F 0 0 t = g (k 1) (k 1)
  metric : ∀ t, C.Fu 0 t = 2*g (DuT t) (k 1)
  metric₂ : ∀ t, C.Fuu 0 t = 2*(g (DuDuT t) (k 1) + g (DuT t) (DuT t))
  longitudinal : ∀ t, C.Fz 0 0 t = 0
  cross : ∀ t, C.G 0 0 t = g (k 1) (ell 1)

namespace Variation
variable (V : Variation I s q i a L κ)

theorem source : g (V.W 0) (k 1) = -a := by
  have e := V.sourceMetric.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    V.orthogonal)
  linarith

theorem first (t) : V.C.Fu 0 t = 0 := by
  rw [V.metric,V.torsion t t.property]
  simp [g,k,transverse]

theorem second (t) : V.C.Fuu 0 t / 2 = test L κ t + g (V.DtW t) (k 1) := by
  rw [V.metric₂,V.commute t t.property,V.torsion t t.property]
  have hn : g (transverse i (-(1/L))) (transverse i (-(1/L))) = (1/L)^2 := by
    simp [g,transverse,pow_two]
  rw [hn]
  unfold test
  linarith only [V.curvature t t.property]

include V in
theorem shortcut (hl : 0 < L) (hk : ContinuousOn κ (Icc 0 L))
    (hn : cost a L κ < 0) : q ∈ reach I s := by
  obtain ⟨Z,U,z0,zL,dz,cu,neg⟩ := correct hl hk V.parallel V.regular V.source
    (by simp [V.fixed,g,k]) hn
  have cz : ContinuousOn Z (Icc 0 L) := fun t ht => (dz t ht).continuousAt.continuousWithinAt
  have h := V.C.perturb cz.domRestrict cu.domRestrict
    (by intro t; simp [V.null,g,k]) V.first (by
      intro t
      rw [V.second,V.longitudinal,V.cross]
      change test L κ t + g (V.DtW t) (k 1) + Z t*0 + 2*U t*g (k 1) (ell 1) < 0
      rw [show g (k 1) (ell 1) = -1 by simp [g,k,ell]]
      linarith only [neg t t.property])
  obtain ⟨u,hs,hf,hi,hv⟩ := ((V.initial.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and
    ((V.final.filter_mono nhdsWithin_le_nhds).and ((V.future Z U dz cu).and h))).exists
  have e := hi hv
  rw [z0,zL,mul_zero,hf] at e
  exact ⟨_,hs,e⟩
end Variation
end
end FromAxioms.NullVariation
