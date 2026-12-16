import FromAxioms.PairForces

/-!
# The static weak-field, slow-motion limit of the geodesic equation

Scale the source by ε. The linearized solution has h₀₀ = hᵢᵢ = −2εΦ
with all off-diagonal entries zero. Use this metric in the geodesic
equation and divide the coordinate acceleration by ε before taking
ε → 0 and v → 0. No relation between the two rates is required.
-/
namespace FromAxioms.NewtonianLimit
noncomputable section
open QEDCoulomb StaticEinstein Filter Topology Forces
open scoped RealInnerProductSpace
abbrev I := Fin 4
abbrev Three := Fin 3 → ℝ
abbrev Symbol := I → I → I → ℝ

def diag (p ε : ℝ) (a : I) := sgn a - 2*ε*p
def g (V : Space → ℝ) (ε : ℝ) (a b : I) (x : Space) :=
  if a = b then diag (V x) ε a else 0

def inv (p ε : ℝ) (a b : I) := if a = b then (diag p ε a)⁻¹ else 0

theorem inverse {p ε : ℝ} (hw : |2*ε*p| < 1) (V : Space → ℝ) (x : Space)
    (hp : V x = p) (a b : I) :
    ∑ c, inv p ε a c * g V ε c b x = if a = b then 1 else 0 := by
  have hn : diag p ε a ≠ 0 := by
    obtain ⟨h1,h2⟩ := abs_lt.mp hw
    fin_cases a <;> simp [diag, sgn] <;> linarith
  simp only [inv, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [g, hp, mul_ite, inv_mul_cancel₀ hn, mul_zero]

def axis : I → Space := Fin.cases 0 (fun i => EuclideanSpace.single i 1)
def component (F : Space) (i : I) := ⟪F, axis i⟫

theorem space_component (F : Space) (i : Fin 3) : component F i.succ = F i := by
  simp [component, axis, EuclideanSpace.inner_single_right]

def dg (V : Space → ℝ) (x : Space) (ε : ℝ) (c a b : I) :=
  fderiv ℝ (g V ε a b) x (axis c)

theorem derivative {V : Space → ℝ} {F x : Space} (hv : HasGradientAt V F x)
    (ε : ℝ) (c a b : I) :
    dg V x ε c a b = if a = b then -(2*ε) * component F c else 0 := by
  by_cases he : a = b
  · subst b
    have h := (hv.hasFDerivAt.const_mul (2*ε)).const_sub (sgn a)
    unfold dg g diag
    simp only [if_true, h.fderiv]
    simp [component]
  · unfold dg g
    simp [he]

/-- Christoffel's formula, evaluated on the static metric. -/
def gamma (V : Space → ℝ) (x : Space) (ε : ℝ) : Symbol := fun a b c =>
  (1/2) * ∑ d, inv (V x) ε a d * (dg V x ε b d c + dg V x ε c d b - dg V x ε d b c)

def scaled (p : ℝ) (F : Space) (ε : ℝ) : Symbol := fun a b c =>
  (diag p ε a)⁻¹ * ((if b = c then component F a else 0) -
    (if a = c then component F b else 0) - (if a = b then component F c else 0))

theorem connection {V : Space → ℝ} {F x : Space} (hv : HasGradientAt V F x)
    (ε : ℝ) (a b c : I) : gamma V x ε a b c = ε * scaled (V x) F ε a b c := by
  simp only [gamma, inv, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    derivative hv, scaled]
  split_ifs <;> ring

/-- The particular diagonal metric used in the slow-motion calculation
has exactly the weak field obtained from the point-mass equation. -/
theorem metric_source (ε G M : ℝ) (i j : I) (φ : Test) :
    (∫ x, (g (phi G M) ε i j x - eta i j) • φ x) =
      ε • metric G M i j φ := by
  by_cases he : i = j
  · subst j
    rw [show metric G M i i = metric G M 0 0 by simp [isotropic], time_component,
      ← MeasureTheory.integral_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, diag, eta, if_true, smul_smul]
    congr 1
    ring
  · simp [g, eta, he, isotropic]

def tangent (v : Three) : I → ℝ := Fin.cases 1 v

def contraction (Γ : Symbol) (v : Three) (a : I) :=
  ∑ b, ∑ c, Γ a b c * tangent v b * tangent v c

def accel (Γ : Symbol) (v : Three) (i : Fin 3) :=
  -contraction Γ v i.succ + v i * contraction Γ v 0

/-- Convert an affinely parametrized geodesic to coordinate time.
The time equation eliminates the second derivative of the clock. -/
theorem change_clock (Γ : Symbol) (v : Three) (i : Fin 3)
    {t : ℝ → ℝ} {τ w u A : ℝ} {velocity : ℝ → ℝ}
    (ht : HasDerivAt t w τ) (hs : HasDerivAt (deriv t) u τ) (hw : w ≠ 0)
    (hv : velocity (t τ) = v i) (ha : HasDerivAt velocity A (t τ))
    (gt : u + w^2 * contraction Γ v 0 = 0)
    (gx : deriv (fun r => velocity (t r) * deriv t r) τ + w^2 * contraction Γ v i.succ = 0) :
    A = accel Γ v i := by
  have he := ((ha.comp τ ht).mul hs).deriv
  simp only [Function.comp_def, ht.deriv, hv] at he
  change deriv (fun r => velocity (t r) * deriv t r) τ = _ at he
  rw [he] at gx
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  unfold accel
  linear_combination gx - v i * gt

theorem factor {V : Space → ℝ} {F x : Space} (hv : HasGradientAt V F x)
    {ε : ℝ} (hε : ε ≠ 0) (v : Three) (i : Fin 3) :
    accel (gamma V x ε) v i / ε = accel (scaled (V x) F ε) v i := by
  have h (a : I) : contraction (gamma V x ε) v a =
      ε * contraction (scaled (V x) F ε) v a := by
    simp only [contraction, connection hv, Finset.mul_sum, mul_assoc]
  rw [accel, h, h, accel]
  field_simp

theorem zero_speed (p : ℝ) (F : Space) (i : Fin 3) :
    accel (scaled p F 0) 0 i = -F i := by
  have ht : tangent 0 = ![1,0,0,0] := by funext a; fin_cases a <;> rfl
  have hs : sgn i.succ = 1 := by fin_cases i <;> rfl
  simp [accel, contraction, ht, Fin.sum_univ_four, scaled, diag, hs, space_component]

theorem continuous_scaled (p : ℝ) (F : Space) (i : Fin 3) :
    ContinuousAt (fun z : ℝ × Three => accel (scaled p F z.1) z.2 i) 0 := by
  have h (a b c : I) : ContinuousAt (fun z : ℝ × Three => scaled p F z.1 a b c) 0 := by
    have hn : diag p 0 a ≠ 0 := by fin_cases a <;> simp [diag, sgn]
    exact (ContinuousAt.inv₀ (show ContinuousAt (fun z : ℝ × Three => diag p z.1 a) 0
      by unfold diag; fun_prop) hn).mul continuousAt_const
  have ht (a : I) : ContinuousAt (fun z : ℝ × Three => tangent z.2 a) 0 := by
    cases a using Fin.cases
    · exact continuousAt_const
    · rename_i j
      exact (continuous_apply j).continuousAt.comp continuousAt_snd
  unfold accel contraction
  fun_prop

variable {α : Type*} {l : Filter α} {ε : α → ℝ} {v : α → Three}

/-- The leading coordinate acceleration per unit field strength. -/
theorem weak_slow {V : Space → ℝ} {F x : Space} (hg : HasGradientAt V F x)
    (he : Tendsto ε l (𝓝 0)) (hn : ∀ᶠ a in l, ε a ≠ 0) (hv : Tendsto v l (𝓝 0))
    (i : Fin 3) :
    Tendsto (fun a => accel (gamma V x (ε a)) (v a) i / ε a) l (𝓝 (-F i)) := by
  have h : Tendsto (fun a => (ε a, v a)) l (𝓝 0) := he.prodMk_nhds hv
  rw [← zero_speed (V x) F i]
  refine ((continuous_scaled (V x) F i).tendsto.comp h).congr' ?_
  filter_upwards [hn] with a ha
  exact (factor hg ha (v a) i).symm

theorem inverse_square (G M : ℝ) {x : Space} (hx : x ≠ 0)
    (he : Tendsto ε l (𝓝 0)) (hn : ∀ᶠ a in l, ε a ≠ 0) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun a => fun i => accel (gamma (phi G M) x (ε a)) (v a) i / ε a) l
      (𝓝 (fun i : Fin 3 => -(G*M / ‖x‖^2) * (‖x‖⁻¹ * x i))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := weak_slow (PairForces.gravity G M x hx) he hn hv i
  convert h using 2
  simp
  ring

end
end FromAxioms.NewtonianLimit
