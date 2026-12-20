import math.DysonMatch
import math.SchrodingerInteraction

/-!
# Time ordered generating functionals for bounded observables

Couple any finite family of bounded operators to independent smooth,
compactly supported complex currents. Rotate by the free dynamics
before summing the vector Dyson series. The infinite-time limit is
eventually constant. No analyticity of unbounded fields is assumed.
-/
namespace Theory.CompactDrive
noncomputable section
set_option autoImplicit false
open SchrodingerMath SchrodingerMath.Series Filter Topology
open scoped InnerProductSpace ContDiff

variable {I : Type*} [Fintype I]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev Source (I : Type*) [Fintype I] :=
  {J : ℝ → I → ℂ // ContDiff ℝ ∞ J ∧ HasCompactSupport J}

def silent (I : Type*) [Fintype I] : Source I := ⟨0, contDiff_const, HasCompactSupport.zero⟩

def Covers (J : Source I) (R : ℝ) := ∀ t, R ≤ |t| → J.val t = 0

theorem covered (J : Source I) : ∃ R : ℝ, 0 < R ∧ Covers J R := by
  obtain ⟨r,hr,sub⟩ := J.property.2.isCompact.isBounded.subset_closedBall_lt 0 0
  refine ⟨r+1, by linarith, fun t ht => image_eq_zero_of_notMem_tsupport ?_⟩
  intro h
  have ht' : |t| ≤ r := by simpa [Metric.mem_closedBall, Real.norm_eq_abs] using sub h
  linarith

variable (F : Stone.Flow H) (A : I → H →L[ℂ] H) (Ω : H) (J : Source I)

def interaction (A : I → H →L[ℂ] H) (J : Source I) (t : ℝ) : H →L[ℂ] H :=
  ∑ i, J.val t i • A i

def drive (F : Stone.Flow H) (A : I → H →L[ℂ] H) (J : Source I) (t : ℝ) : H →L[ℂ] H :=
  -Complex.I • Interaction.rotate F (interaction A J) t

theorem drive_apply (t : ℝ) (x : H) :
    drive F A J t x =
      -Complex.I • F.U (-t) (∑ i, J.val t i • A i (F.U t x)) := by
  simp only [drive, smul_apply, Interaction.rotate_apply, interaction,
    sum_apply]

theorem drive_off {R : ℝ} (h : Covers J R) (t : ℝ) (ht : R ≤ |t|) : drive F A J t = 0 := by
  ext x
  simp [drive_apply, h t ht]

variable [CompleteSpace H]

theorem regular : Regular (drive F A J) := by
  have h : Regular (interaction A J) := by
    intro x
    simp only [interaction, sum_apply, smul_apply]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp J.property.1.continuous).smul continuous_const
  exact fun x => continuous_const.smul (Interaction.rotate_regular F h x)

def amplitude (R : ℝ) : ℂ := ⟪Ω, solution (drive F A J) (-R) Ω R⟫_ℂ

def functional : ℂ := limUnder atTop (amplitude F A Ω J)

theorem stable {R S : ℝ} (h : Covers J R) (hs : R ≤ S) :
    amplitude F A Ω J S = amplitude F A Ω J R := by
  simp only [amplitude, solution, term_stable (regular F A J) (drive_off F A J h) hs]

theorem limit {R : ℝ} (h : Covers J R) :
    Tendsto (amplitude F A Ω J) atTop (𝓝 (amplitude F A Ω J R)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop R).mono fun _ hs => (stable F A Ω J h hs).symm)

theorem at_radius {R : ℝ} (h : Covers J R) :
    functional F A Ω J = amplitude F A Ω J R := (limit F A Ω J h).limUnder_eq

theorem series {R : ℝ} (h : Covers J R) :
    HasSum (fun k => ⟪Ω, term (drive F A J) (-R) Ω k R⟫_ℂ) (functional F A Ω J) := by
  rw [at_radius F A Ω J h]
  exact (innerSL ℂ Ω).hasSum (summable (-R) Ω (regular F A J) R).hasSum

theorem normalized (hΩ : ‖Ω‖ = 1) : functional F A Ω (silent I) = 1 := by
  rw [at_radius F A Ω _ (R := 0) (fun _ _ => rfl), amplitude, neg_zero,
    initial _ _ (regular F A _), inner_self_eq_norm_sq_to_K, hΩ]
  simp

variable [CompleteSpace K] {F} {A} {G : Stone.Flow K} {B : I → K →L[ℂ] K}

omit [CompleteSpace H] [CompleteSpace K] in
theorem drive_map (U : H ≃ₗᵢ[ℂ] K)
    (time : ∀ t x, U (F.U t x) = G.U t (U x)) (matchA : ∀ i x, U (A i x) = B i (U x))
    (t : ℝ) (x : H) : U (drive F A J t x) = drive G B J t (U x) := by
  simp only [drive_apply, map_smul, time, map_sum, matchA]

theorem matching (U : H ≃ₗᵢ[ℂ] K)
    (time : ∀ t x, U (F.U t x) = G.U t (U x)) (matchA : ∀ i x, U (A i x) = B i (U x)) :
    functional F A Ω J = functional G B (U Ω) J := by
  obtain ⟨r,_,h⟩ := covered J
  rw [at_radius F A Ω J h, at_radius G B _ J h, amplitude, amplitude,
    ← solution_map U (regular F A J) (drive_map J U time matchA), U.inner_map_map]

end
end Theory.CompactDrive
