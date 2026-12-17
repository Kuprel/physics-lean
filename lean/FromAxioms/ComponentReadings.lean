import FromAxioms.HistoryReadings
import FromAxioms.FieldPulses

/-!
# Component readings on the reconstructed laboratory domain

A free spinor index contributes one weight. Extra contracted indices
occur in pairs. Reversal permutes the index list. The finite frequency
balls measure second moments before the integration over all momenta.
-/
namespace FromAxioms
noncomputable section
open Filter Topology MeasureTheory SourceNode LaboratoryLimit LocalVacuum
  HistoryReadings LorentzSpectrum ObserverSpectrum
open scoped ComplexConjugate

variable {A ι F E : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Lab A ι F} {n : ℕ}

namespace ComponentReadings

structure Panel (ι F E : Type*) [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  adj : ι → ι
  reverse : F → F
  free : ι → Fin n → Bool
  pairs : ι → List (Bool × Bool)
  μ : ι → Measure Four
  state : ι → (Four → ℝ) → E
  boost : ι → ℝ → E →ₗ[ℝ] E
  fourier : F →ₗ[ℂ] Four → ℂ

variable (P : Panel ι F E n)

def indices (i : ι) := List.ofFn (P.free i) ++ (P.pairs i).flatMap (fun p => [p.1,p.2])
def up (i : ι) := (indices P i).count true
def down (i : ι) := (indices P i).count false

theorem count (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp <;> omega

theorem pairs (l : List (Bool × Bool)) :
    (l.flatMap (fun p => [p.1,p.2])).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem rank (i) : ∃ k, up P i + down P i = n + 2*k := by
  exact ⟨(P.pairs i).length,by rw [up,down,count,indices,List.length_append,List.length_ofFn,pairs]⟩
end ComponentReadings

open ComponentReadings (up down indices)

structure SourceNode.A19.componentScan (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) : Prop where
  distinguish : Function.Injective L.source
  flip : Function.Involutive P.reverse
  reversal : ∀ i f, star (L.source i f) = L.source (P.adj i) (P.reverse f)
  perm : ∀ i, (indices P (P.adj i)).Perm (indices P i)
  localCount : ∀ i, IsFiniteMeasureOnCompacts (P.μ i)
  budget : ∀ i, ∃ d : ℕ, Integrable (fun p => ((1 + SpectralBoost.energy p.1)^d)⁻¹) (P.μ i)
  intensity : ∀ i f, Continuous f → HasCompactSupport f → ‖P.state i f‖^2 = ∫ p, (f p)^2 ∂P.μ i
  preserve : ∀ i x v, ‖P.boost i x v‖^2 = ‖v‖^2
  calibrated : ∀ i x, 0 < x → ∀ f, Continuous f → HasCompactSupport f →
    P.state i (f ∘ change x) = Real.sqrt (x^(up P i)/x^(down P i)) • P.boost i x (P.state i f)
  finiteBin : ∀ i f (k : ℕ), IntegrableOn (fun p => ‖P.fourier f p‖^2)
    (Metric.closedBall 0 (k:ℝ)) (P.μ i)
  read : ∀ i f, Tendsto (fun k : ℕ =>
    ∫ p in Metric.closedBall 0 (k:ℝ), ‖P.fourier f p‖^2 ∂P.μ i) atTop
    (𝓝 (z.mean (star (L.source i f) * L.source i f)).re)

namespace ComponentReadings
variable {P : Panel ι F E n} {z : State A} (d : A19.componentScan L z P)
  {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ι → ℝ → ℕ → ℝ → Prop}
  (a22 : A22 s)
  (copies : ∀ i, A22.repeatable s vac (ObserverReadings.windows (P.μ i)) (prep i))

omit [StarModule ℂ A] in
include d in
theorem involution : Function.Involutive P.adj := by
  intro i
  apply d.distinguish
  ext f
  have h := congrArg star (d.reversal i f)
  rw [star_star,d.reversal,d.flip] at h
  exact h.symm

omit [StarModule ℂ A] in
include d in
theorem finite (i f) : Integrable (fun p => ‖P.fourier f p‖^2) (P.μ i) := by
  have cover : AECover (P.μ i) atTop (fun k : ℕ => Metric.closedBall 0 (k:ℝ)) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  exact cover.integrable_of_integral_tendsto_of_nonneg_ae _ (d.finiteBin i f)
    (ae_of_all _ fun _ => sq_nonneg _) (d.read i f)

omit [StarModule ℂ A] in
include d in
theorem second (i f) : (z.mean (star (L.source i f) * L.source i f)).re =
    ∫ p, ‖P.fourier f p‖^2 ∂P.μ i := by
  have cover : AECover (P.μ i) atTop (fun k : ℕ => Metric.closedBall 0 (k:ℝ)) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique (d.read i f) (cover.integral_tendsto_of_countably_generated
    (finite d i f))

def packets (d : A19.componentScan L z P) (a22 : A22 s)
    (copies : ∀ i, A22.repeatable s vac (ObserverReadings.windows (P.μ i)) (prep i))
    (i) : Packets E (up P i) (down P i) := by
  letI := d.localCount i
  let boost (x : ℝ) : E →ₗᵢ[ℝ] E :=
    ⟨P.boost i x,fun v => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (d.preserve i x v)⟩
  exact ObserverReadings.packets a22 (copies i) (d.budget i) (P.state i)
    (d.intensity i) boost (d.calibrated i)

variable (w : A19.historyWords L) (T : Translates z (histories w))

def components (w : A19.historyWords L) (d : A19.componentScan L z P) (a22 : A22 s)
    (copies : ∀ i, A22.repeatable s vac (ObserverReadings.windows (P.μ i)) (prep i)) :
    Components z (histories w) E n where
  adj := P.adj
  «conj» := P.reverse
  reverse := d.reversal
  up := up P
  down := down P
  rank := rank P
  packets := packets d a22 copies
  fourier := P.fourier
  second := second d
  finite := finite d

local notation "M₀" => multiplet z (histories w) T (components w d a22 copies)

theorem interacting_field_model :
    let M := M₀
    Function.Involutive M.adj ∧ (∀ i, M.up (M.adj i) = M.up i) ∧
      (∀ i, M.down (M.adj i) = M.down i) ∧
      (∀ i, ∀ᵐ p ∂(M.S i).μ, forward p) ∧
      InteractingStatistics.cyclic (fun i => M.X i) M.sep M.Ω ∧
      Nonempty (SpectralFields.LinearTests (field M)) := by
  exact ⟨involution d,fun i => (d.perm i).count_eq true,fun i => (d.perm i).count_eq false,
    fun i => (spectralData ((M₀).S i)).support,
    (M₀).vacuum,⟨ObserverSpectrum.linear M₀⟩⟩

include T in
theorem vacuum_motion (t u : ℝ) :
    motion z (histories w) t u z.vacuum = z.vacuum := by
  rw [State.vacuum,shifted z _ T,map_one]

end ComponentReadings

/-- The longitudinal and transverse meters are calibrated separately.
The longitudinal separation lies in the positive light-coordinate box.
Each probe contributes one half of the transverse Gaussian exponent. -/
def SourceNode.A19.spacelikeScan (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) (i : ι) : Prop :=
  (∃ f, 0 < (z.mean (star (L.source i f) * L.source i f)).re) ∧
  ∃ (J : SpacelikeSmearing.Test) (l r : SpectralBoost.Mom → ℂ),
    (∀ p, conj (l p) * r p = ∫ x, SpacelikeSmearing.wave 1 0 p x ∂J.σ) ∧
    ∀ k : ℕ, ∃ f g, P.reverse f = f ∧ P.reverse g = g ∧
      (∀ x ∈ L.support f, ∀ y ∈ L.support g,
        SpacelikeSmearing.box (y.2-x.2+(y.1-x.1), y.2-x.2-(y.1-x.1))) ∧
      ∀ p : Four,
        let a := (1/((k:ℝ)+1)) • p.2
        let b := axis (up P i) (down P i) p
        P.fourier f p = (Real.exp (-‖a‖^2/2) : ℝ) * l b ∧
        P.fourier g p = (Real.exp (-‖a‖^2/2) : ℝ) * r b

namespace ComponentReadings
variable {P : Panel ι F E n} {z : State A} (w : A19.historyWords L)
  (T : Translates z (histories w)) (d : A19.componentScan L z P)
  {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ι → ℝ → ℕ → ℝ → Prop}
  (a22 : A22 s)
  (copies : ∀ i, A22.repeatable s vac (ObserverReadings.windows (P.μ i)) (prep i))
local notation "M₀" => multiplet z (histories w) T (components w d a22 copies)

def transverse : SpacetimeFields.Profile :=
  ⟨FieldPulses.gaussian,FieldPulses.profile.1,FieldPulses.profile.2.1,
    FieldPulses.profile.2.2.1⟩

theorem product (x : SpectralBoost.Mom) (a b : ℂ) :
    inner ℂ ((Real.exp (-‖x‖^2/2) : ℝ) * a) ((Real.exp (-‖x‖^2/2) : ℝ) * b) =
    FieldPulses.gaussian x * (conj a * b) := by
  have e : Real.exp (-‖x‖^2) = Real.exp (-‖x‖^2/2) * Real.exp (-‖x‖^2/2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [RCLike.inner_apply',FieldPulses.gaussian,e,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

theorem spacelike_field_tests {i} (h : A19.spacelikeScan L z P i) :
    ∃ v, (M₀).X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests (field M₀) i) := by
  obtain ⟨⟨v,hv⟩,test,l,r,e,pairs⟩ := h
  choose f g hf hg sep scan using pairs
  refine ⟨v,?_,⟨⟨f,g,hf,hg,?_,test,transverse,?_⟩⟩⟩
  · change z.representation (L.source i v) ≠ 0
    intro hz
    rw [← z.pair,← z.create,hz,LinearMap.zero_apply,inner_zero_left,Complex.zero_re] at hv
    exact lt_irrefl 0 hv
  · intro k x hx y hy
    obtain ⟨⟨s,_⟩,t,_⟩ := sep k x hx y hy
    rw [abs_lt]
    constructor <;> linarith [neg_le_abs (x.2-y.2)]
  · intro k p
    change inner ℂ (P.fourier (f k) p) (P.fourier (g k) p) = _
    rw [(scan k p).1,(scan k p).2,product,e]
    rfl

end ComponentReadings
end
end FromAxioms
