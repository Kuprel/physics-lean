import math.CompactDrive

/-!
# Infinite-time response to a compactly supported operator source

The entire outgoing interaction-picture vector stabilizes. It suffices
for the interaction to be strongly continuous on individual vectors.
All orders in the Dyson series are included.
-/
namespace Theory.ScatteringResponse
noncomputable section
set_option autoImplicit false
open SchrodingerMath SchrodingerMath.Series Filter Topology
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (F : Stone.Flow H) (V : ℝ → H →L[ℂ] H)

def pulse (t : ℝ) := -Complex.I • Interaction.rotate F V t

theorem pulse_apply (t : ℝ) (x : H) :
    pulse F V t x = -Complex.I • F.U (-t) (V t (F.U t x)) := rfl

theorem pulse_bound (t : ℝ) : ‖pulse F V t‖ ≤ ‖V t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [pulse_apply, norm_smul, norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using (V t).le_opNorm (F.U t x)

theorem pulse_off {R : ℝ} (h : ∀ t, R ≤ |t| → V t = 0) (t : ℝ) (ht : R ≤ |t|) :
    pulse F V t = 0 := by
  ext x
  simp [pulse_apply, h t ht]

variable [CompleteSpace H]

theorem regular (hc : Regular V) : Regular (pulse F V) :=
  fun x => continuous_const.smul (Interaction.rotate_regular F hc x)

def evolve (x : H) (r : ℝ) := solution (pulse F V) (-r) x r
def out (x : H) := limUnder atTop (evolve F V x)
def response (x : H) := ⟪x,out F V x⟫_ℂ

theorem series (hc : Regular V) (x : H) (r : ℝ) :
    HasSum (fun k => term (pulse F V) (-r) x k r) (evolve F V x r) :=
  (summable (-r) x (regular F V hc) r).hasSum

theorem settles (hc : Regular V) {R : ℝ} (h : ∀ t, R ≤ |t| → V t = 0) (x : H) :
    ∀ᶠ r in atTop, evolve F V x r = evolve F V x R := by
  filter_upwards [eventually_ge_atTop R] with r hr
  simp only [evolve, solution, term_stable (regular F V hc) (pulse_off F V h) hr]

theorem at_radius (hc : Regular V) {R : ℝ} (h : ∀ t, R ≤ |t| → V t = 0) (x : H) :
    out F V x = evolve F V x R :=
  (tendsto_const_nhds.congr' ((settles F V hc h x).mono fun _ e => e.symm)).limUnder_eq

theorem complete_series (hc : Regular V) {R : ℝ} (h : ∀ t, R ≤ |t| → V t = 0) (x : H) :
    HasSum (fun k => ⟪x,term (pulse F V) (-R) x k R⟫_ℂ) (response F V x) := by
  rw [response, at_radius F V hc h]
  exact (innerSL ℂ x).hasSum (series F V hc x R)

theorem normalized {x : H} (hx : ‖x‖ = 1) : response F 0 x = 1 := by
  have h : Regular (0 : ℝ → H →L[ℂ] H) := fun _ => continuous_const
  rw [response, at_radius F _ h (R := 0) (fun _ _ => rfl), evolve, neg_zero,
    initial _ _ (regular F _ h), inner_self_eq_norm_sq_to_K, hx]
  simp

variable [CompleteSpace K] {F V} {G : Stone.Flow K} {W : ℝ → K →L[ℂ] K}

theorem transport (U : H ≃ₗᵢ[ℂ] K) (hc : Regular V)
    (uf : ∀ t x, U (F.U t x) = G.U t (U x)) (uv : ∀ t x, U (V t x) = W t (U x))
    (x : H) (r : ℝ) : U (evolve F V x r) = evolve G W (U x) r := by
  exact solution_map U (regular F V hc) (by intro t y; simp only [pulse_apply, map_smul, uf, uv])
    _ _ _

theorem outgoing (U : H ≃ₗᵢ[ℂ] K) (hc : Regular V) (hd : Regular W)
    (uf : ∀ t x, U (F.U t x) = G.U t (U x)) (uv : ∀ t x, U (V t x) = W t (U x))
    {R : ℝ} (h : ∀ t, R ≤ |t| → V t = 0) (k : ∀ t, R ≤ |t| → W t = 0) (x : H) :
    U (out F V x) = out G W (U x) := by
  rw [at_radius F V hc h, at_radius G W hd k, transport U hc uf uv]

end
end Theory.ScatteringResponse
