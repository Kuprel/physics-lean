import math.QuadraticLocalKick
import math.QuadraticSqueeze

/-!
# Colour from a single localized survival experiment

Fix one doubled nonzero packet, one pulse area and one spatial averaging
rule. The measured quantity is a probability. Its limit determines the
colour count without comparing phases or vector states.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies PairRemoval PacketLocalization MeasureTheory Filter Topology
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {H I K Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D : ℕ} {x : I → H} {α : Act I} {f : Prep I → K}
  (m : Model (D:ℂ)⁻¹ x f) (h : Stationary α x)
  {L : Y → Fin 2 → I} (c : ∀ i, Continuous fun y => x (L y i))
  {i : I} {a : Y} (e : L a = twice i) {μ : Measure Y} [IsProbabilityMeasure μ] (w : Weights μ a)
  {d : ℕ → ℝ}

def localPulse (i : I) (u : ℝ) (p : ∀ n, 0 < d n) (n : ℕ) : Profile x Y :=
  (((squeeze i).kick u).compress (p n)).localized c (a := fun _ => a) (fun _ => w) n

def Model.returnProbability (i : I) (u : ℝ) (p : ∀ n, 0 < d n) (n : ℕ) :=
  ‖m.continuumResponse h μ (localPulse c w i u p n)‖^2

include e in
theorem Model.local_probability (q : 0 < D) (v : x i ≠ 0) (u : ℝ)
    (p : ∀ n, 0 < d n) (b : Tendsto d atTop (𝓝 0)) :
    Tendsto (m.returnProbability h c w i u p) atTop
      (𝓝 (Squeezing.survival D (2*u*‖x i‖^2))) := by
  have l := m.local_kick h c b (squeeze i) (a' := fun _ => a)
    (fun _ => e) (fun _ => w) p u (f vac)
  rw [← m.survival h q v u]
  exact (tendsto_const_nhds.inner (𝕜 := ℂ) l).norm.pow 2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {g : Prep I → E} {M : ℕ} (m' : Model (M:ℂ)⁻¹ x g)

include e in
theorem local_colours (q : 0 < D) (r : 0 < M) (v : x i ≠ 0) {u : ℝ} (z : 0 < u)
    (p : ∀ n, 0 < d n) (b : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => m.returnProbability h c w i u p n - m'.returnProbability h c w i u p n)
      atTop (𝓝 0) ↔ D = M := by
  have l := (m.local_probability h c e w q v u p b).sub
    (m'.local_probability h c e w r v u p b)
  have a : 0 < 2*u*‖x i‖^2 := mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr v) 2)
  constructor
  · intro s
    exact (Squeezing.survival_injective q r a).mp (sub_eq_zero.mp (tendsto_nhds_unique l s))
  intro s
  rw [(Squeezing.survival_injective q r a).mpr s,sub_self] at l
  exact l

end
end Theory.QuadraticWords
