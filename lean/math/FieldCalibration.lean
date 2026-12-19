import math.WeakGravity
import math.PhotonSource
import math.PartOnePremises

/-!
# Response, calibration and time evolution

The physical source predicates allow different response laws. In the
two-vector sector, a zero-frequency test decides whether a free light
mode exists for arbitrary coefficients.
-/
namespace Theory.FieldCalibration
noncomputable section
open Set Filter Topology Forces

section Metric
open WeakField VariationalResponse

theorem cover_of_packets {K : Symbol} {Ω : Set Vec}
    (packets : ∀ k h, Free K k h → ∃ p : ℕ → Vec,
      (∀ n, p n ∈ Ω ∨ -p n ∈ Ω) ∧ Tendsto p atTop (𝓝 k)) : CoversWaves K Ω := by
  intro k h free
  obtain ⟨p,hp,lim⟩ := packets k h free
  let U := closure Ω ∪ (fun x : Vec => -x) ⁻¹' closure Ω
  have hc : IsClosed U := isClosed_closure.union (isClosed_closure.preimage continuous_neg)
  exact hc.mem_of_tendsto lim (Eventually.of_forall fun n =>
    (hp n).imp (fun a => subset_closure a) (fun a => subset_closure a))

theorem contact_not_regular :
    ¬ Regular (fun _ => ContinuousLinearMap.id ℝ Field) := by
  intro h
  have eq := h.constant (h := fun _ _ => 1) (fun _ _ => rfl)
  exact one_ne_zero (congrFun (congrFun eq 0) 0)

theorem zero_symbol_uncovered :
    Regular 0 ∧
    (∀ L : Frame, ∀ k ∈ ({0} : Set Vec), Matrix.mulVec L k ∈ ({0} : Set Vec)) ∧
    ¬ CoversWaves 0 {0} := by
  refine ⟨⟨contDiffAt_const,?_,?_,?_⟩,?_,?_⟩
  · intro L _ k h
    simp
  · intro k h _ i j
    rfl
  · intro k h _ j
    simp [divergence]
  · rintro L k hk
    simp_all
  · intro cover
    let k : Vec := ![1,0,0,0]
    have free : Free 0 k (fun _ _ => 1) := by
      refine ⟨fun _ _ => rfl,0,1,1,0,by norm_num [riemann,k],?_⟩
      simp
    have hz : k = 0 := by simpa using cover k _ free
    exact one_ne_zero (congrFun hz 0)
end Metric

section Electromagnetism
open LocalInertial

/-- Simple flat divergence has exactly the affine-field calibration.
This specifies one law, and does not force all laws to have its order. -/
theorem divergence_law {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (p : A →ₐ[ℝ] ℝ) (x : Fin 4 → A)
    (hx : Coordinates δ x) : Calibrated δ p x (fun _ _ _ d => source d) := by
  intro M N _ _
  exact congrArg source (funext (slope δ p x hx M N))

theorem fourth_order_obstruction :
    ¬ ∃ a b : ℝ, ∀ (k A : Fin 4 → ℝ) i, candidate1 a b k A i = (ksq k)^2 * A i := by
  rintro ⟨a,b,h⟩
  let k : Fin 4 → ℝ := ![1,0,0,0]
  have eq := PremiseLinks.candidate1_two_derivatives a b 2 k k 0
  rw [h,h] at eq
  norm_num [ksq,kdot,k,Fin.sum_univ_four,sgn,vec4_2,vec4_3] at eq
end Electromagnetism

section Time
open PartOnePremises

theorem stationary_of_readings {M I : Type*} [Group M] [TopologicalSpace M]
    (E : ℝ → ℝ → M) (read : M → I → ℝ) (cal : Topology.IsEmbedding read)
    (same : ∀ t s a i, read (E (t+a) (s+a)) i = read (E t s) i)
    (seq : ∀ t s u, E s u * E t s = E t u)
    (varies : ∀ i, Continuous fun t => read (E 0 t) i) :
    TimeShift E ∧ Continuous (E 0) ∧ E 0 0 = 1 ∧
    ∀ s t, E 0 (s+t) = E 0 s * E 0 t := by
  have shift : TimeShift E := by
    intro t s a
    apply cal.injective
    funext i
    exact same t s a i
  refine ⟨shift,cal.continuous_iff.mpr (continuous_pi varies),?_,
    group_law_of_TimeShift E seq shift⟩
  exact mul_left_cancel ((seq 0 0 0).trans (mul_one _).symm)
end Time

section Light
open PhotonFromStability PhotonElimination PhotonAction PhotonEnergy MassiveResponse

/-- At zero momentum the two mass terms decouple. The heavy component
may be chosen zero even when its own mass vanishes. -/
theorem static_iff_zero {M g b d u v : ℝ} :
    (∃ A B, A ≠ 0 ∧ extremum M g b d u v 0 0 A B) ↔ u = 0 := by
  have hz : ksq (0 : Vec) = 0 := by simp [ksq]
  constructor
  · rintro ⟨A,B,ha,h⟩
    have eq := ((free_null_iff hz).mp h).1
    rw [smul_zero,add_zero] at eq
    exact (smul_eq_zero.mp eq).resolve_right ha
  · rintro rfl
    exact ⟨1,0,one_ne_zero,(free_null_iff hz).mpr (by simp)⟩

/-- The static and null tests agree throughout this quadratic family.
No floor on the trial energies or restriction on the coefficients is needed. -/
theorem static_iff_light_general {M g b d u v : ℝ} :
    lightMode M g b d u v ↔
      ∃ A B, A ≠ 0 ∧ extremum M g b d u v 0 0 A B :=
  lightMode_iff_zero.trans static_iff_zero.symm

/-- With a floor on the trial energies the static test also detects gauge
invariance of the action and the standard heavy longitudinal coefficient.
The floor is used only for these two conclusions. The heavy mass can have
either sign or be zero. The static solution needs a nonzero light
component, and its field strength can vanish. -/
theorem static_iff_light_of_bound {M g b d u v L : ℝ}
    (bound : PremiseLinks.EnergyFloor (range (energy M g b d u v)) L) :
    (lightMode M g b d u v ∧ PhotonAction.Gauge M g b d u ∧ v = 0) ↔
      ∃ A B, A ≠ 0 ∧ extremum M g b d u v 0 0 A B := by
  refine ⟨fun h => static_iff_light_general.mp h.1, fun h => ?_⟩
  obtain ⟨hb,hd,hv,_⟩ := PhotonStability.restrictions bound
  exact ⟨static_iff_light_general.mpr h,
    (PhotonAction.coefficients ..).mpr ⟨hb,hd,static_iff_zero.mp h⟩,hv⟩
end Light
end
end Theory.FieldCalibration
