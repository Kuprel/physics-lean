import FromAxioms.SharpRotation

/-!
# Rotation identity at strictly ordered times

At positive ordered Euclidean times the infinitesimal identity survives
localization of every time slot. Only one-dimensional integration by
parts is needed. The other slots use positivity of normalized averages.
-/
namespace FromAxioms.SharpWard
open Filter Topology Function Complex Finset
open SmearFourth (Weak)
open ScalarTransfer (Model)
open BulkDistribution (Test Φ)
open BulkState (state)
open PlaneWard (X generator ordinary)
open PlaneAction (rotation)
open SliceSections (insert)
open SliceMaps (Spatial restrict)
open SharpRotation (K)
open SharpAnalytic (M D tube)
open FiniteTube (axis)
open SectionDecay (Tests Times Profiles q)
open SliceApprox (smooth)
noncomputable section
variable {k : ℕ} {t r : ℝ} {ht : Weak t} (A : Model ht) {s : Times k}

theorem positive (h : axis s ∈ tube k) (i : Fin k) : 0 < s i := by
  suffices ∀ n, ∀ j : Fin k, j.val = n → 0 < s j from this _ _ rfl
  intro n
  induction n with
  | zero =>
    intro j p
    have a : (TimeGaps.gaps 0 (axis s) j).im < 0 := h j
    simpa [TimeGaps.gaps,TimeGaps.previous,axis,p] using a
  | succ n ih =>
    intro j p
    let u : Fin k := ⟨j.val-1,by omega⟩
    have a : (TimeGaps.gaps 0 (axis s) j).im < 0 := h j
    have b : 0 < j.val := by omega
    have c : 0 < s u := ih u (by unfold u; simp [p])
    have e : s u < s j := by
      rw [TimeGaps.gaps,TimeGaps.previous,dif_pos b] at a
      change (axis s j - axis s u).im < 0 at a
      simp only [axis,sub_im,mul_im,neg_re,ofReal_re,I_im,mul_one,neg_im,
        ofReal_im,neg_zero,I_re,mul_zero,add_zero] at a
      linarith
    exact c.trans e

def value (i : Fin k) (F : Tests k) (u : Times k) := K A i (F i) u (q u F)

theorem cont (h : axis s ∈ tube k) (F : Tests k) (i : Fin k) :
    ContinuousAt (value A i F) s := by
  have c : Continuous (fun u => q u F) :=
    SectionDecay.joint.comp (continuous_id.prodMk continuous_const)
  exact (SharpRotation.continuous A h (q s F) i (F i)).comp
    (f := fun u => (u,q u F)) (x := s) (continuous_id.prodMk c).continuousAt

theorem replace (i : Fin k) (F : Tests k) (u : Times k) (x : ℝ) :
    K A i (F i) (update u i x) (q u F) = value A i F (update u i x) := by
  have a (v : Spatial) :
      update (q u F) i v = update (q (update u i x) F) i v := by
    funext j
    by_cases p : j = i
    · subst j
      simp only [update_self]
    simp only [update_of_ne p,q]
  simp only [value,K,a]

def probes (s : Times k) (F : Tests k) (r : ℝ) : Tests k :=
  if hr : 0 < r then fun j => smooth (F j) (s j) hr else F

def variation (ht : Weak t) (i : Fin k) (G : Tests k) :=
  ((ordinary ht k (update G i (generator rotation (G i)))) : ℂ)

theorem bound (h : axis s ∈ tube k) (F : Tests k) (i : Fin k) (hr : 0 < r)
    {z : ℂ} {ε : ℝ} (b : ∀ u : Times k, (∀ j, s j ≤ u j ∧ u j ≤ s j+r) →
      axis u ∈ tube k ∧ ‖value A i F u - z‖ ≤ ε) :
    ‖variation ht i (probes s F r) - z‖ ≤ ε := by
  rw [variation,probes,dif_pos hr]
  let G : Tests k := fun j => smooth (F j) (s j) hr
  change ‖(state ht (∏ j, Φ ht (update G i (generator rotation (G i)) j)) : ℂ) - z‖ ≤ ε
  rw [PlaneWard.prod_update,mul_comm]
  refine SharpSmears.bound ht (fun j => (positive h j).le) hr F (univ.erase i)
    (Φ ht (SharpBump.probe (F i) (s i) hr)) ?_
  intro u hu
  rw [mul_comm]
  have box (x : ℝ) (hx : x ∈ Set.Icc (s i) (s i+r)) :
      ∀ j, s j ≤ update u i x j ∧ update u i x j ≤ s j+r := by
    intro j
    by_cases a : j = i
    · subst j; rw [update_self]; exact hx
    rw [update_of_ne a]
    have p := hu j (mem_erase.mpr ⟨a,mem_univ _⟩)
    exact ⟨p.1.le,p.2.le⟩
  exact SharpRotation.estimate A u (q u F) i (F i) (positive h i).le hr
    (fun x hx => (b _ (box x hx)).1)
    (fun x hx => by rw [replace]; exact (b _ (box x hx)).2)

theorem limit (h : axis s ∈ tube k) (F : Tests k) (i : Fin k) :
    Tendsto (fun r => variation ht i (probes s F r)) (𝓝[>] 0) (𝓝 (value A i F s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have e : ∀ᶠ u in 𝓝 s, axis u ∈ tube k ∧ ‖value A i F u - value A i F s‖ ≤ ε/2 := by
    refine ((SharpRotation.axis_cont.tendsto s).eventually
      (SharpAnalytic.opened.eventually_mem h)).and ?_
    filter_upwards [(cont A h F i).tendsto.eventually
      (Metric.ball_mem_nhds _ (half_pos p))] with u hu
    rw [dist_eq_norm] at hu
    exact hu.le
  obtain ⟨δ,d,b⟩ := Metric.eventually_nhds_iff.mp e
  filter_upwards [Ioo_mem_nhdsGT d] with r hr
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (bound A h F i hr.1 ?_) (half_lt_self p)
  intro u hu
  apply b
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.1.le).mpr ?_) hr.2
  intro j
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hu j).1)]
  linarith only [(hu j).2]

theorem zero (hs : 2*t ≤ UniformClustering.radius) (h : axis s ∈ tube k) (F : Tests k) :
    ∑ i, value A i F s = 0 := by
  have e (r : ℝ) : ∑ i, variation ht i (probes s F r) = 0 := by
    rw [← ofReal_zero]
    simpa only [variation,PlaneWard.variation,ofReal_sum] using
      congrArg Complex.ofReal (PlaneWard.euclidean ht hs (probes s F r))
  exact tendsto_nhds_unique (tendsto_finsetSum univ fun i _ => limit A h F i)
    (tendsto_const_nhds.congr fun r => (e r).symm)

end
end FromAxioms.SharpWard
