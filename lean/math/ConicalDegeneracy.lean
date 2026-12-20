import math.ConicalEmergence
import math.ConicalArea
import math.ThermalExact

/-!
# Exact degeneracy at fixed spherical fields

Specify the full smooth metric function and the oriented electric field.
The matching states have exactly the same two energy levels. In
particular the two signs of an electric charge are distinguished.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open ThermalCircle (System plus minus growth)
open ThermalCircle.Exact (level Quadratic)

def metricOf {n : ℕ} (L : ℝ) (u : System n) :=
  metricFunction L (massDatum n (plus n u) (minus n u))
    (fluxDatum n L (plus n u) (minus n u))

def fieldOf {n : ℕ} (L : ℝ) (u : System n) :=
  strength (fluxDatum n L (plus n u) (minus n u))

def states (n : ℕ) (L E F : ℝ) : Set (System n) :=
  {u | metricOf L u = metricFunction L (massDatum n E F) (fluxDatum n L E F) ∧
    fieldOf L u = strength (fluxDatum n L E F)}

variable {n : ℕ} {L E F e a : ℝ} {A B : ℕ → ℕ}

theorem field_injective (h : strength e = strength a) : e = a := by
  have k : (2:Fn) = Schwarzschild.constFn 2 := (map_ofNat _ 2).symm
  have z := congrArg (fun x : Fn => x.val 0) h
  simpa [strength,U,AntiDeSitter.expCoord,k,Schwarzschild.constFn] using z

theorem states_iff (hn : 0 < n) (hL : 0 < L) (u : System n) :
    u ∈ states n L E F ↔ plus n u = E ∧ minus n u = F := by
  rw [states,Set.mem_ofPred_eq,metricOf,fieldOf]
  constructor
  · rintro ⟨x,y⟩
    have b := field_injective y
    have h := (identify hL hL x).2.1
    have nn : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold massDatum at h
    unfold fluxDatum at b
    field_simp at h b
    constructor <;> linarith
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem identical (hn : 0 < n) (hL : 0 < L) (u : System n) :
    u ∈ states n L E F ↔
      Match L (newton n L) E F (massDatum n (plus n u) (minus n u))
        (fluxDatum n L (plus n u) (minus n u)) := by
  rw [matching hn hL]
  constructor
  · intro h
    obtain ⟨e,f⟩ := (states_iff hn hL u).mp h
    rw [e,f]
    exact ⟨rfl,rfl⟩
  rintro ⟨e,f⟩
  rw [states,Set.mem_ofPred_eq,metricOf,fieldOf,e,f]
  exact ⟨rfl,rfl⟩

theorem lattice (hn : 0 < n) (hL : 0 < L) (i j : ℕ) :
    states n L ((i:ℝ)-n/48) ((j:ℝ)-n/48) = ThermalCircle.Exact.fixed n i j :=
  Set.ext (states_iff hn hL)

theorem populated (hn : 0 < n) (hL : 0 < L) (x : Quadratic A E) (y : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) :
    ∀ᶠ s in atTop, (states n L (level n A s) (level n B s)).Finite ∧
      0 < (states n L (level n A s) (level n B s)).ncard := by
  filter_upwards [ThermalCircle.Exact.inhabited hn x y he hf] with s hs
  rw [level,level,lattice hn hL]
  exact ⟨ThermalCircle.Exact.finite hn _ _,hs⟩

theorem degeneracy_limit (hn : 0 < n) (hL : 0 < L) (x : Quadratic A E) (y : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) :
    Tendsto (fun s : ℕ => log ((states n L (level n A s) (level n B s)).ncard : ℝ)/s)
      atTop (𝓝 (growth n E F)) := by
  simp_rw [level,lattice hn hL]
  exact ThermalCircle.Exact.high_energy hn x y he hf

theorem area_limit (hn : 0 < n) (hL : 0 < L) (x : Quadratic A E) (y : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) :
    Tendsto (fun s : ℕ =>
      (horizonArea n L (level n A s) (level n B s) / newton n L) / s)
      atTop (𝓝 (4*growth n E F)) := by
  have g : Tendsto (fun s : ℕ =>
      growth n (level n A s/(s:ℝ)^2) (level n B s/(s:ℝ)^2)) atTop (𝓝 (growth n E F)) :=
    (((((x.levels n).const_mul (n:ℝ)).div_const 12).sqrt).add
      ((((y.levels n).const_mul (n:ℝ)).div_const 12).sqrt)).const_mul (2*π)
  apply (g.const_mul 4).congr'
  filter_upwards [eventually_gt_atTop 0,(x.large he n).eventually (eventually_gt_atTop 0),
    (y.large hf n).eventually (eventually_gt_atTop 0)] with s hs ha hb
  have p : 0 < (s:ℝ) := by exact_mod_cast hs
  have a := area_value hn hL (by positivity : 0 < level n A s/(s:ℝ)^2)
    (by positivity : 0 < level n B s/(s:ℝ)^2) p
  rw [mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)] at a
  rw [a]
  field_simp

theorem exact_quarter (hn : 0 < n) (hL : 0 < L) (x : Quadratic A E) (y : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) :
    Tendsto (fun s : ℕ => log ((states n L (level n A s) (level n B s)).ncard : ℝ) /
      (horizonArea n L (level n A s) (level n B s) / newton n L)) atTop (𝓝 (1/4)) := by
  have g : 0 < growth n E F := by unfold growth; positivity
  have d := (degeneracy_limit hn hL x y he hf).div (area_limit hn hL x y he hf) (by positivity)
  rw [show growth n E F/(4*growth n E F) = 1/4 by field_simp] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact div_div_div_cancel_right₀ (by positivity : (s:ℝ) ≠ 0) _ _

end
end Theory.ThermalSphere
