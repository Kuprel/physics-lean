import FromAxioms.WeakGravity
import FromAxioms.LocalInertial
import FromAxioms.PhotonSource
import FromAxioms.PartOnePremises

/-!
# Response, calibration and time evolution

The physical source predicates allow different response laws. In the
two-vector sector, a zero-frequency test decides whether a free light
mode exists once the energy comparison has been made.
-/
namespace FromAxioms.FieldCalibration
noncomputable section
open Set Filter Topology SourceNode Forces

section Metric
open WeakField VariationalResponse

/-- A smooth linear contact term already fails the required Ward law. -/
theorem contact :
    PhotonSource.physics 1 ∧ ¬ Regular (fun _ => ContinuousLinearMap.id ℝ Field) := by
  refine ⟨PhotonSource.light_mode_undetermined.2.1,fun h => ?_⟩
  have eq := h.constant (h := fun _ _ => 1) (fun _ _ => rfl)
  exact one_ne_zero (congrFun (congrFun eq 0) 0)

/-- Even a regular response does not determine the spectral support.
The zero symbol allows a disturbance with nonzero tidal curvature.
The singleton zero spectrum is frame invariant and bounded below. -/
theorem uncovered :
    PhotonSource.physics 1 ∧ Regular 0 ∧
    (∀ L : Frame, ∀ k ∈ ({0} : Set Vec), Matrix.mulVec L k ∈ ({0} : Set Vec)) ∧
    ¬ CoversWaves 0 {0} := by
  refine ⟨PhotonSource.light_mode_undetermined.2.1,⟨contDiffAt_const,?_,?_,?_⟩,?_,?_⟩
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

theorem cover_of_packets {K : Symbol} {Ω : Set Vec}
    (packets : ∀ k h, Free K k h → ∃ p : ℕ → Vec,
      (∀ n, p n ∈ Ω ∨ -p n ∈ Ω) ∧ Tendsto p atTop (𝓝 k)) : CoversWaves K Ω := by
  intro k h free
  obtain ⟨p,hp,lim⟩ := packets k h free
  let U := closure Ω ∪ (fun x : Vec => -x) ⁻¹' closure Ω
  have hc : IsClosed U := isClosed_closure.union (isClosed_closure.preimage continuous_neg)
  exact hc.mem_of_tendsto lim (Eventually.of_forall fun n =>
    (hp n).imp (fun a => subset_closure a) (fun a => subset_closure a))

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

/-- A linear four-derivative term cannot be represented by the
homogeneous two-derivative ansatz. -/
theorem higher_order :
    PhotonSource.physics 1 ∧
    ¬ ∃ a b : ℝ, ∀ (k A : Fin 4 → ℝ) i, candidate1 a b k A i = (ksq k)^2 * A i := by
  refine ⟨PhotonSource.light_mode_undetermined.2.1,?_⟩
  rintro ⟨a,b,h⟩
  let k : Fin 4 → ℝ := ![1,0,0,0]
  have eq := PremiseLinks.candidate1_two_derivatives a b 2 k k 0
  rw [h,h] at eq
  norm_num [ksq,kdot,k,Fin.sum_univ_four,sgn,vec4_2,vec4_3] at eq

end Electromagnetism

section Time
open PartOnePremises

/-- Compare the same preparation and readout with two clock origins.
The topology on devices is recovered from their separating probabilities. -/
theorem stationary {M I : Type*} [Group M] [TopologicalSpace M]
    (E : ℝ → ℝ → M) (read : M → I → ℝ) (cal : Topology.IsEmbedding read)
    (a19 : A19 (fun a : ℝ => fun t : ℝ × ℝ => read (E (t.1+a) (t.2+a))))
    (seq : ∀ t s u, E s u * E t s = E t u)
    (varies : ∀ i, Continuous fun t => read (E 0 t) i) :
    TimeShift E ∧ Continuous (E 0) ∧ E 0 0 = 1 ∧
    ∀ s t, E 0 (s+t) = E 0 s * E 0 t := by
  have shift : TimeShift E := by
    intro t s a
    apply cal.injective
    funext i
    simpa only [add_zero] using a19 a 0 (t,s) i
  refine ⟨shift,cal.continuous_iff.mpr (continuous_pi varies),?_,
    group_law_of_TimeShift E seq shift⟩
  exact mul_left_cancel ((seq 0 0 0).trans (mul_one _).symm)

end Time

section Light
open PhotonFromStability PhotonElimination PhotonAction PhotonEnergy MassiveResponse

/-- A homogeneous, source-free, static solution with a nonzero light
component is enough. Its field strength can vanish. The conclusion is
a propagating null solution with nonzero field strength. -/
theorem static_iff_light {M g b d u v : ℝ} {G : Type*} {s : G → Set ℝ}
    (a22 : A22 s) (gen : G) (vac : ℝ)
    (trials : ∀ x, ∃ e ∈ s gen, e ≤ vac + energy M g b d u v x) (mass : 0 < M) :
    lightMode M g b d u v ↔
      ∃ A B, A ≠ 0 ∧ extremum M g b d u v 0 0 A B := by
  obtain ⟨l,hl⟩ := a22 gen
  have bound : PremiseLinks.EnergyFloor (range (energy M g b d u v)) (l-vac) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨e,he,le⟩ := trials x
    linarith [show l ≤ e from hl he]
  have hk : |ksq (0 : Vec)| < M^2 := by simpa [ksq,kdot] using sq_pos_of_pos mass
  have zero (A : Vec) : effective M g 0 A = 0 := by
    have h : leading 0 A = 0 := by simpa [leading] using maxwell_scale 0 0 A
    rw [effective,h,smul_zero]
  rw [massless_iff bound mass]
  constructor
  · intro hu
    obtain ⟨B,hB⟩ := (solved bound mass hk 0 1).mpr (by rw [zero,hu,zero_smul,add_zero])
    exact ⟨1,B,one_ne_zero,hB⟩
  · rintro ⟨A,B,ha,hb⟩
    have eq := (solved bound mass hk 0 A).mp ⟨B,hb⟩
    rw [zero,zero_add] at eq
    exact (smul_eq_zero.mp eq).resolve_right ha

end Light
end
end FromAxioms.FieldCalibration
