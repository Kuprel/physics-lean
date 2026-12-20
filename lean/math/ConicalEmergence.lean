import math.ConicalRigidity
import math.ConicalQuantum
import math.ConicalEntropy

/-!
# Four-dimensional data extracted from quantum frame measurements

All expressions on the left are made from the two transports. The
radial coordinate is measured by the squared norm of an angular turn.
The electric potential comes from reversing one internal velocity.
The Einstein-frame interval is the minimum over that velocity, with
the standard circle factor. The spatial sphere and the coupling of
the transports to stress remain part of the model.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real AdSGlobal
open ThermalCircle (System plus minus)

def collapsed (L : ℝ) (A B : ℝ → SL) (t r x θ u w i j : ℝ) :=
  √(reading L A B t r x θ 0 0 0 0 1) *
    sInf (Set.range (reading L A B t r x θ u w i j))

def signed (L : ℝ) (A B : ℝ → SL) (t r x θ : ℝ) :=
  let f := reading L A B t r x θ 1 0 0 0
  (f 1 - f (-1)) / (4*reading L A B t r x θ 0 0 0 0 1)

def Extracts (L : ℝ) (A B : ℝ → SL) (μ e : ℝ) : Prop :=
  ∀ t r x θ, 0 < r → signed L A B t r x θ = potential e r ∧
    ∀ u w i j, collapsed L A B t r x θ u w i j = interval L μ e r θ u w i j

variable {m d l : ℕ} {L r : ℝ} {v : System m} {α : Fin d} {β : Fin l}
variable {A B : ℝ → SL}

theorem Flows.extracts (h : Flows L v α β A B) (hL : 0 < L) :
    let E := plus (m+1) (ThermalCircle.Wave.active v α.val β.val)
    let F := minus (m+1) (ThermalCircle.Wave.active v α.val β.val)
    Extracts L A B (massDatum (m+1) E F) (fluxDatum (m+1) L E F) := by
  intro E F t y x θ hy
  constructor
  · dsimp only [signed,E,F]
    rw [h.square hL hy,h.square hL hy,h.square hL hy]
    simp only [line,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,
      sub_zero,one_pow,zero_add]
    field_simp
    ring
  intro u w i j
  rw [collapsed,h.radius hL hy,(h.minimum hL hy t x θ u w i j).1.csInf_eq]
  exact mul_div_cancel₀ _ hy.ne'

theorem Extracts.unique {μ e μ' e' : ℝ}
    (h : Extracts L A B μ e) (k : Extracts L A B μ' e') : μ = μ' ∧ e = e' := by
  have a := h 0 1 0 0 one_pos
  have b := k 0 1 0 0 one_pos
  have q : e = e' := by simpa [potential] using a.1.symm.trans b.1
  have z := (a.2 1 0 0 0).symm.trans (b.2 1 0 0 0)
  simp [line,lapse,profile,q] at z
  exact ⟨z,q⟩

/-- Existence of the flows and of the geometry, and uniqueness within
the ansatz. The sign of the magnetic flux is selected to be nonnegative. -/
theorem reconstruction (hL : 0 < L) (v : System m) (α : Fin d) (β : Fin l) :
    let E := plus (m+1) (ThermalCircle.Wave.active v α.val β.val)
    let F := minus (m+1) (ThermalCircle.Wave.active v α.val β.val)
    ∃ A B, Flows L v α β A B ∧
      ∃! d : (ℝ × ℝ) × (ℝ × ℝ),
        Extracts L A B d.1.1 d.1.2 ∧ 0 < d.2.1 ∧ 0 ≤ d.2.2 ∧
        Spacetime d.2.1 (metricFunction L d.1.1 d.1.2) (strength d.1.2) d.2.2 ∧
        Match L (newton (m+1) L) E F d.1.1 d.1.2 := by
  intro E F
  obtain ⟨⟨A,B⟩,h,_⟩ := develop L v α β
  have t := h.extracts hL
  obtain ⟨p,⟨hp,hq,sol⟩,uq⟩ := forced hL (massDatum (m+1) E F) (fluxDatum (m+1) L E F)
  refine ⟨A,B,h,((massDatum (m+1) E F,fluxDatum (m+1) L E F),p),
    ⟨t,hp,hq,sol,(matching (Nat.succ_pos _) hL).mpr ⟨rfl,rfl⟩⟩,?_⟩
  rintro ⟨⟨a,b⟩,y⟩ ⟨g,hy,hz,sy,_⟩
  have m0 : a = massDatum (m+1) E F := (g.unique t).1
  have e0 : b = fluxDatum (m+1) L E F := (g.unique t).2
  subst a b
  exact Prod.ext rfl (uq y ⟨hy,hz,sy⟩)

end
end Theory.ThermalSphere
