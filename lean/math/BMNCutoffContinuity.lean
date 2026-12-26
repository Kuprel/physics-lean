import math.BMNCutoffLaw

/-!
# Continuity and bracketing near an isolated pair
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Filter Topology Set
variable {ι : Type*} {F : Filter ι} {M : ι → ℕ} {z : ι → ℝ} {g : ℝ} {n : ℕ}

theorem continuous_det (M : ℕ) (z : ℝ) {e : ℝ} (r : Regular g n e) :
    ContinuousAt (fun x => (system M g n x z).det) e := by
  have a := total_continuous M r (light g) (light g)
  have b := total_continuous M r (light g) (heavy g)
  have c := total_continuous M r (heavy g) (heavy g)
  exact ((continuousAt_const.add (continuousAt_const.mul a)).mul
    (continuousAt_const.sub (continuousAt_const.mul c))).add ((continuousAt_const.mul b).pow 2)

theorem continuous_value (M : ℕ) (z : ℝ) {e : ℝ} (r : Regular g n e) :
    ContinuousAt (fun x => value M g n x z) e := by
  have a := total_continuous M r (light g) (light g)
  have b := total_continuous M r (light g) (heavy g)
  have c := total_continuous M r (heavy g) (heavy g)
  have u : ContinuousAt (fun x => (system M g n x z).a) e :=
    continuousAt_const.add (continuousAt_const.mul a)
  have v : ContinuousAt (fun x => (system M g n x z).b) e := continuousAt_const.mul b
  have w : ContinuousAt (fun x => (system M g n x z).c) e :=
    continuousAt_const.sub (continuousAt_const.mul c)
  exact (continuousAt_const.mul ((w.mul continuousAt_const).add (v.mul continuousAt_const))).sub
    (continuousAt_const.mul ((u.mul continuousAt_const).sub (v.mul continuousAt_const)))

theorem continuous_test (M : ℕ) (z : ℝ) {e : ℝ} (r : Regular g n e) :
    ContinuousAt (fun x => test M g n x z) e :=
  ((continuousAt_id.sub continuousAt_const).mul (continuous_det M z r)).sub
    (continuousAt_const.mul (continuous_value M z r))

theorem choose_eventual {P : ι → ℝ → Prop} (h : ∀ᶠ i in F, ∃ x, P i x) :
    ∃ f : ι → ℝ, ∀ᶠ i in F, P i (f i) := by
  classical
  let f (i : ι) := if a : ∃ x, P i x then a.choose else 0
  refine ⟨f,h.mono fun i hi => ?_⟩
  simp only [f,dite_eq_left hi]
  exact hi.choose_spec

theorem bracket {a b : ι → ℝ} (hg : 0 < g)
    (ha : Tendsto a F (𝓝 (bulkEnergy g n))) (hb : Tendsto b F (𝓝 (bulkEnergy g n)))
    (le : ∀ᶠ i in F, a i ≤ b i) (p : ι → ℝ)
    (left : ∀ᶠ i in F, p i * test (M i) g n (a i) (z i) < 0)
    (right : ∀ᶠ i in F, 0 < p i * test (M i) g n (b i) (z i)) :
    ∃ e : ι → ℝ, Tendsto e F (𝓝 (bulkEnergy g n)) ∧
      ∀ᶠ i in F, test (M i) g n (e i) (z i) = 0 := by
  obtain ⟨l,u,hlu,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {x | Regular g n x} ∈ 𝓝 (bulkEnergy g n) from regular_near hg n)
  have t : ∀ᶠ i in F, ∃ x, x ∈ Icc (a i) (b i) ∧ test (M i) g n x (z i) = 0 := by
    filter_upwards [ha.eventually_mem (lt_mem_nhds hlu.1),
      hb.eventually_mem (gt_mem_nhds hlu.2),le,left,right] with i hi hj hk hx hy
    have c : ContinuousOn (fun x => p i * test (M i) g n x (z i)) (Icc (a i) (b i)) := by
      intro x hxi
      have r : Regular g n x := h (Icc_subset_Ioo hi hj hxi)
      exact (continuousAt_const.mul (continuous_test _ _ r)).continuousWithinAt
    obtain ⟨x,hxi,y⟩ := intermediate_value_Icc hk c (show (0:ℝ) ∈ Icc _ _ from ⟨hx.le,hy.le⟩)
    have d : p i ≠ 0 := left_ne_zero_of_mul (ne_of_lt hx)
    exact ⟨x,hxi,(mul_eq_zero.mp y).resolve_left d⟩
  obtain ⟨e,he⟩ := choose_eventual t
  exact ⟨e,tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    (he.mono fun _ hi => hi.1.1) (he.mono fun _ hi => hi.1.2),he.mono fun _ hi => hi.2⟩

end
end Theory.PlaneWave.Cutoff
