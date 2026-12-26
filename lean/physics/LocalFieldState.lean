import math.LocalFieldState
import physics.BoundedInteraction

/-!
# A non-Gaussian Euclidean moment state with a localized interaction

The mesh goes to zero and the surrounding torus grows. The interaction occupies a unit
square and its time reflection. One and the same limit defines the
expectations of all products of uniformly bounded-variance probes.
-/
namespace Theory.LocalFieldState
open MeasureTheory ProbabilityTheory StableTilt Real Filter Topology
open QuarticGibbs QuarticLattice BoundedInteraction NelsonStability SchwingerLimit
noncomputable section

open TorusReflection (flip)

variable {t : ℝ}

theorem absolute (ht : 0 ≤ t) (F : observables) :
    ∃ B : ℝ, ∀ n, |eval t F n| ≤ B := by
  obtain ⟨Z,_,hz⟩ := NelsonStability.uniform (show 0 ≤ 2*t by positivity)
    (show (0:ℝ) < 2 by norm_num)
  have h : Good F.val := F.property
  obtain ⟨B,hB⟩ := h.moments 1
  refine ⟨B+Z,fun n => ?_⟩
  have b : (∫ x, (F.val n x)^2 ∂free n) ≤ B := by simpa only [pow_one] using hB n
  have z : (∫ x, exp (-(2*t)*(model n).action x) ∂free n) ≤ Z := by
    unfold model free
    rw [action le_rfl]
    exact hz le_rfl (area n) (by positivity) le_rfl
  have p : GaussianVertex.Centered (free n) := QuarticLattice.centered n 1
  apply abs_le.mpr
  refine ⟨?_,LocalWickMoments.compare p _ ht (h.obs n) b z⟩
  have r := LocalWickMoments.compare p _ ht ((Observable.const _ (-1)).mul (h.obs n))
    (show (∫ x, ((-1:ℝ)*F.val n x)^2 ∂free n) ≤ B by simp only [neg_one_mul,neg_sq]; exact b) z
  rw [HermiteResponse.scale,neg_one_mul] at r
  unfold eval
  linarith only [r]

open QuarticTori (sizes)

theorem converges (ht : 0 ≤ t) (F : observables) :
    ∃ y, Tendsto (eval t F) (along sizes) (𝓝 y) := by
  obtain ⟨B,h⟩ := absolute ht F
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:ℝ) B).ultrafilter_le_nhds'
    ((Ultrafilter.of sizes).map (eval t F)) (by
      rw [Ultrafilter.mem_map]
      change ∀ᶠ i in along sizes, eval t F i ∈ Metric.closedBall 0 B
      exact Eventually.of_forall fun i => by simpa [Metric.mem_closedBall] using h i)
  rw [Ultrafilter.coe_map] at hy
  exact ⟨y,hy⟩

def state (ht : 0 ≤ t) : observables →ₗ[ℝ] ℝ where
  toFun F := (converges ht F).choose
  map_add' F G := by
    have e : eval t (F+G) = fun n => eval t F n + eval t G n := by
      funext n
      exact HermiteResponse.add (model n).stable ht
        ((show Good F.val from F.property).obs n) ((show Good G.val from G.property).obs n)
    exact tendsto_nhds_unique (converges ht (F+G)).choose_spec
      (e.symm ▸ ((converges ht F).choose_spec.add (converges ht G).choose_spec))
  map_smul' r F := by
    have e : eval t (r • F) = fun n => r * eval t F n := by
      funext n
      exact HermiteResponse.scale (f := F.val n) r
    exact tendsto_nhds_unique (converges ht (r • F)).choose_spec
      (e.symm ▸ ((converges ht F).choose_spec.const_mul r))

theorem tendsto (ht : 0 ≤ t) (F : observables) :
    Tendsto (eval t F) (along sizes) (𝓝 (state ht F)) := (converges ht F).choose_spec

theorem normalized (ht : 0 ≤ t) : state ht 1 = 1 := by
  have e : eval t 1 = fun _ => 1 := funext fun n => HermiteResponse.const (model n).stable ht 1
  have p := tendsto ht 1
  rw [e] at p
  exact tendsto_nhds_unique p tendsto_const_nhds

theorem positive (ht : 0 ≤ t) (F : observables) : 0 ≤ state ht (F^2) := by
  apply ge_of_tendsto (tendsto ht _)
  refine Eventually.of_forall fun n => ?_
  have o := (show Good F.val from F.property).obs n
  rw [← HermiteResponse.const (model n).stable ht 0]
  exact HermiteResponse.mono (model n).stable ht (Observable.const _ _) (o.pow 2)
    (fun _ => sq_nonneg _)

theorem centered (ht : 0 ≤ t) : state ht sample = 0 := by
  have e : eval t sample = fun _ => 0 := by
    funext n
    have h : GaussianVertex.Centered (free n) := QuarticLattice.centered n 1
    have a := (model n).centered (probe n 1 (PlateauProbe.shape n)) h t
    simp only [Grid.moment,pow_one] at a
    exact a
  have p := tendsto ht sample
  rw [e] at p
  exact tendsto_nhds_unique p tendsto_const_nhds

/-- Strict negativity in an actual common moment limit, with no
convergence or uniform-integrability hypotheses on that limit. -/
theorem strict :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, ∀ ht : 0 < t, t ≤ δ →
      state ht.le (sample^4) - 3 * (state ht.le (sample^2))^2 ≤ -12*t ∧ -12*t < 0 := by
  obtain ⟨δ,hδ,r⟩ := BoundedInteraction.uniform (show (0:ℝ) < 2 by norm_num)
  refine ⟨δ,hδ,fun t ht hu => ⟨?_,mul_neg_of_neg_of_pos (by norm_num) ht⟩⟩
  apply le_of_tendsto ((tendsto ht.le (sample^4)).sub
    (((tendsto ht.le (sample^2)).pow 2).const_mul 3))
  exact Eventually.of_forall (fun n => r le_rfl (area n)
    (fun i => PlateauProbe.bounded i) (signal n) ht hu)

end
end Theory.LocalFieldState

/-!
# Reflection positivity of the localized moment state

Split the action between a region and its time reflection. The
fixed rows contribute half to each factor, including sites common
to the two squares. Apply free reflection positivity to the damped
positive-time test before taking the common limit.
-/
namespace Theory.MirrorState
open MeasureTheory ProbabilityTheory StableTilt Real Filter Topology
open QuarticGibbs QuarticLattice LocalFieldState TorusReflection QuarticReflection
open SchwingerLimit
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {t : ℝ}

/-- Test F may be an arbitrary measurable function of the positive
half and both fixed time slices. The product must represent an
observable of the same algebra on which the limit was constructed. -/
theorem reflection (ht : 0 ≤ t) (A : observables) (F : ∀ n, TestR n)
    (hf : ∀ n, Measurable (F n))
    (matchPair : ∀ᶠ n in QuarticTori.sizes, A.val n = pair (F n)) :
    0 ≤ state ht A := by
  apply ge_of_tendsto (LocalFieldState.tendsto ht A)
  filter_upwards [(QuarticTori.even.and matchPair).filter_mono (refines _)] with n hn
  have obs := (show Good A.val from A.property).obs n
  unfold eval
  rw [hn.2] at obs ⊢
  exact finite hn.1 ht _ (hf n) obs

end
end Theory.MirrorState

/-!
# The quartic weight in the limiting algebra

All moments of the action and of each nonnegative-coupling Boltzmann
factor are bounded in the free state. Consequently the limiting state
is exactly the normalized tilt of the common free limit.
-/
namespace Theory.LocalDensity
open MeasureTheory ProbabilityTheory StableTilt Real Filter Topology
open QuarticGibbs QuarticLattice LocalFieldState NelsonStability SchwingerLimit
noncomputable section
variable {t : ℝ}

def weight (ht : 0 ≤ t) : observables := by
  refine ⟨fun n x => exp (-t*(model n).action x),?_,?_⟩
  · intro n
    have h := (model n).stable
    have c : Continuous (fun x => exp (-t*(model n).action x)) :=
      (continuous_const.mul h.cont).rexp
    refine ⟨c,fun p _ => ?_⟩
    obtain ⟨B,_,hb⟩ := h.bound
    apply MemLp.of_bound c.aestronglyMeasurable (exp (t*B))
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hb x) ht]
  intro k
  obtain ⟨Z,_,hz⟩ := NelsonStability.uniform (show 0 ≤ (k:ℝ)*2*t by positivity)
    (show (0:ℝ) < 2 by norm_num)
  refine ⟨Z,fun n => ?_⟩
  have e (a : ℝ) : (exp (-t*a)^k)^2 = exp (-(k*2*t)*a) := by
    rw [← pow_mul,← exp_natCast_mul]
    push_cast
    ring_nf
  unfold model free
  rw [action le_rfl]
  simp_rw [e]
  exact hz le_rfl (area n) (by positivity) le_rfl

theorem weight_action (ht : 0 ≤ t) (n : ℕ) (x : Space n) :
    (weight ht).val n x = exp (-t * interaction.val n x) := rfl

theorem partition (ht : 0 ≤ t) : 1 ≤ state (le_refl 0) (weight ht) := by
  apply ge_of_tendsto (LocalFieldState.tendsto (le_refl 0) (weight ht))
  refine Eventually.of_forall fun n => ?_
  rw [eval,at_zero]
  have e := LocalWickMoments.partition (QuarticLattice.centered n 1) (model n) ht
  simp only [raw,one_mul] at e
  exact e

theorem tilt (ht : 0 ≤ t) (F : observables) :
    state ht F = state (le_refl 0) (F * weight ht) / state (le_refl 0) (weight ht) := by
  have h := (LocalFieldState.tendsto (le_refl 0) (F * weight ht)).div
    (LocalFieldState.tendsto (le_refl 0) (weight ht))
    (zero_lt_one.trans_le (partition ht)).ne'
  have eq : eval 0 (F * weight ht) / eval 0 (weight ht) = eval t F := by
    funext n
    simp only [Pi.div_apply,eval,at_zero]
    unfold mean raw
    simp only [one_mul]
    rfl
  rw [eq] at h
  exact tendsto_nhds_unique (LocalFieldState.tendsto ht F) h

end
end Theory.LocalDensity

/-!
# Continuity of localized limiting correlations

Mean-square equivalence in the free limit suffices to replace an
observable in any polynomial correlation of the interacting limit.
-/
namespace Theory.LocalContinuity
open MeasureTheory ProbabilityTheory StableTilt Real Filter Topology
open QuarticLattice LocalFieldState LocalDensity SchwingerLimit
open QuarticTori (sizes)
noncomputable section
variable {t : ℝ}

theorem cauchy (ht : 0 ≤ t) (F G : observables) :
    state ht (F*G)^2 ≤ state ht (F^2) * state ht (G^2) := by
  have h (r : ℝ) : 0 ≤ state ht (F^2)*(r*r) + (2 * state ht (F*G))*r + state ht (G^2) := by
    have e : (r • F + G)^2 = (r*r) • (F^2) + (2*r) • (F*G) + G^2 := by
      simp only [Algebra.smul_def,map_mul,map_ofNat]
      ring
    have z := LocalFieldState.positive ht (r • F + G)
    rw [e,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at z
    linarith only [z]
  have d := discrim_le_zero h
  unfold discrim at d
  linarith only [d]

theorem continuity (ht : 0 ≤ t) (F G : observables) :
    state ht (F*G)^2 ≤ state (le_refl 0) (F^2) * state (le_refl 0) ((G * weight ht)^2) := by
  rw [tilt ht,mul_assoc,div_pow]
  apply le_trans _ (cauchy (le_refl 0) F (G*weight ht))
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (partition ht))

theorem replace (ht : 0 ≤ t) {F G : observables}
    (h : Tendsto (fun n => ∫ x, (F.val n x - G.val n x)^2 ∂free n) (along sizes) (𝓝 0))
    (P : observables) : state ht (F*P) = state ht (G*P) := by
  have e : state (le_refl 0) ((F-G)^2) = 0 := by
    apply tendsto_nhds_unique (LocalFieldState.tendsto _ _)
    have u : eval 0 ((F-G)^2) = fun n => ∫ x, (F.val n x - G.val n x)^2 ∂free n := by
      funext n
      rw [eval,at_zero]
      rfl
    rwa [u]
  have a := continuity ht (F-G) P
  rw [e,zero_mul,sub_mul,map_sub] at a
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (a.antisymm (sq_nonneg _)))

/-- A simultaneous result for a fixed interaction region. The topology
of the limit is convergence of all the indicated expectations along
the same ultrafilter. Spatial and temporal homogeneity are not claimed. -/
theorem construction :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    ∃ S : observables →ₗ[ℝ] ℝ,
      Tendsto spacing (along sizes) (𝓝 0) ∧
      Tendsto (fun n => (Fintype.card (Axis n) : ℝ) * spacing n) (along sizes) atTop ∧
      (∀ F, Tendsto (eval t F) (along sizes) (𝓝 (S F))) ∧
      S 1 = 1 ∧ (∀ F, 0 ≤ S (F^2)) ∧
      (∀ (A : observables) (F : ∀ n, MirrorState.TestR n), (∀ n, Measurable (F n)) →
        (∀ᶠ n in sizes, A.val n = MirrorState.pair (F n)) → 0 ≤ S A) ∧
      S sample = 0 ∧ 0 < S (sample^2) ∧ S (sample^4) - 3*(S (sample^2))^2 ≤ -12*t ∧ -12*t < 0 := by
  obtain ⟨δ,hδ,h⟩ := LocalFieldState.strict
  refine ⟨δ,hδ,fun t ht hu => ?_⟩
  obtain ⟨b,p⟩ := h t ht hu
  refine ⟨state ht.le,QuarticTori.joint.1.mono_left (refines _),
    QuarticTori.joint.2.mono_left (refines _),LocalFieldState.tendsto ht.le,
    normalized ht.le,LocalFieldState.positive ht.le,MirrorState.reflection ht.le,
    centered ht.le,?_,b,p⟩
  have z := LocalFieldState.positive ht.le sample
  have a := LocalFieldState.positive ht.le (sample^2)
  rw [← pow_mul] at a
  refine lt_of_le_of_ne z ?_
  intro e
  rw [← e] at b
  change 0 ≤ state ht.le (sample^4) at a
  linarith only [b,p,a]

end
end Theory.LocalContinuity
