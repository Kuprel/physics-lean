import FromAxioms.SpacelikeWindow
import FromAxioms.WindowTests
import FromAxioms.ObservedTests

/-!
# A scalar zero mode in the original laboratories

Two source shapes and a position label suffice for a separated test.
The only occupied momentum is zero. Translations move the labels and
act trivially on this mode. This realizes the hypotheses on a specific
sector, without inferring nonzero momentum states or higher spin.
-/
namespace FromAxioms.ScalarLaboratory
open Filter Topology LaboratoryLimit LaboratoryCluster LocalVacuum HistoryMotion
  LorentzSpectrum SpacelikeSmearing WindowBoost WindowLimits WindowTests
  QubitFromModel QuantumConsequences QuantumTheory LabInterference
noncomputable section

abbrev Label := ℂ × ℂ × ℂ

def fourier : Label →ₗ[ℂ] Four → ℂ where
  toFun f p := f.1 + f.2.1 * transform SpacelikeWindow.test 1 0 p.1
  map_add' := by intros; ext p : 1; simp [add_mul]; ring
  map_smul' := by intros; ext p : 1; simp [mul_add,mul_assoc]

theorem continuous (f : Label) : Continuous (fourier f) :=
  continuous_const.add (continuous_const.mul ((SpacelikeWindow.continuous _).comp continuous_fst))

def source : Label →ₗ[ℂ] ℂ := (LinearMap.proj (0 : Four)).comp fourier

theorem reverse (f : Label) : star (source f) = source (star f) := by
  simp [source,fourier,SpacelikeWindow.at_zero,mul_comm]

def histories : Histories ℂ Unit Label where
  source _ := source
  generate N h _ a := by simpa using N.smul_mem a h
  sep f g := f.2.2.re ≠ g.2.2.re
  symm _ _ h := Ne.symm h
  extent f := |f.2.2.re|
  shift t u f := (f.1,f.2.1,f.2.2 + ↑(t-u))
  preserves _ _ _ _ h := by simpa using h
  apart f g t u h := by
    simp only [gap,Complex.add_re,Complex.ofReal_re] at *
    intro he
    linarith [le_abs_self f.2.2.re,neg_le_abs g.2.2.re,abs_nonneg (t+u)]
  move _ _ := StarAlgHom.id ℂ ℂ
  origin _ := rfl
  translate _ _ _ _ := rfl

theorem spanning : generated ℂ := by
  intro a
  have h : (1:ℂ) ∈ Submodule.span ℂ {u : ℂ | star u * u = 1} :=
    Submodule.subset_span (by simp)
  simpa using Submodule.smul_mem _ a h

theorem mean (s : State ℂ) (a : ℂ) : s.mean a = a := by
  have e := s.mean.map_smul a 1
  simpa [s.unit] using e

variable {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops ℂ)

include rules in
theorem samples : Nonempty (Samples ops ℂ) := by
  obtain ⟨D⟩ := exists_port rules
  obtain ⟨x,hx,_⟩ := ObservedTests.calibration D 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨⟨fun _ => 1,fun _ => x,fun _ => hx,fun _ => StarAlgHom.ofId ℂ _⟩⟩

theorem exact_average (a : ℂ) (n : ℕ) : average rules P a n = a := by
  obtain ⟨s,he⟩ := finite_state rules P n
  exact (he a).symm.trans (mean s a)

theorem stationary : uniform rules P histories := by
  intro t u a
  change Tendsto (fun k => average rules P a k - average rules P a k) _ _
  simp

theorem energy (d : ℝ × ℝ) : FiniteHistoryTests.run histories rules P d := by
  intro a
  have he (k : ℕ) (t : ℝ) : FiniteHistoryTests.signal histories rules P d a k t =
      (‖a‖^2 : ℝ) := by
    change average rules P (star a * a) k = _
    rw [exact_average,mul_comm,Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  constructor
  · apply Metric.uniformEquicontinuous_iff.mpr
    exact fun ε hp => ⟨1,one_pos,fun x y _ i => by rw [he,he,dist_self]; exact hp⟩
  · intro n ε hp
    exact Eventually.of_forall fun k => by
      simp only [he,intervalIntegral.integral_const,Complex.smul_im,Complex.ofReal_im,smul_zero]
      exact neg_nonpos.mpr hp.le

def counts : Readings :=
  PositiveLinearMap.mk₀
    { toFun := fun g => g 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (fun _ h => h 0)

def counter : Counter rules P where
  counts _ := counts
  record g := g 0
  close g := by
    simp only [exact_average,Complex.ofReal_re]
    change Tendsto (fun _ : ℕ => g 0 - g 0) _ _
    simp

theorem cutoff {f : Four → ℝ} (hc : Continuous f) (hp : ∀ p, 0 ≤ f p) :
    ∃ g : ℕ → Window, scan f g ∧ ∀ n, g n 0 = f 0 := by
  choose u he hk _ hb using fun n : ℕ =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_closedBall (0:Four) (n:ℝ))
      isOpen_univ (Set.subset_univ _)
  let g : ℕ → Window := fun n =>
    ⟨⟨fun p => u n p * f p,(u n).continuous.mul hc⟩,
      (show HasCompactSupport ⇑(u n) from hk n).mul_right⟩
  have same (n : ℕ) (p : Four) (h : dist p 0 ≤ n) : g n p = f p := by
    change u n p * f p = f p
    rw [he n (Metric.mem_closedBall.mpr h)]
    exact one_mul _
  refine ⟨g,⟨fun n p => ⟨mul_nonneg (hb n p).1 (hp p),
    mul_le_of_le_one_left (hp p) (hb n p).2⟩,fun p => ?_⟩,
    fun n => same n 0 (by simp)⟩
  exact tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (dist p 0))).mono fun n hn => (same n p hn).symm)

theorem near : WindowTests.slope (counter rules P) 0 0 := by
  intro g ε hp
  exact Eventually.of_forall fun t => Eventually.of_forall fun k => by
    change dist (t⁻¹ * (move t g 0 - g 0)) ((((0:ℕ):ℝ)-↑(0:ℕ)) * g 0) ≤ ε
    have e : move t g 0 = g 0 := by
      change g (change (Real.exp t) 0) = g 0
      simp [change,SpectralBoost.boost]
      rfl
    simpa [e] using hp.le

theorem dark : negative (counter rules P) := by
  intro c v y z _ _ g hg
  have he : g 0 = 0 := by
    by_contra hn
    have hh := hg.2 0 hn
    simp [ObserverSpectrum.observed,SpectralBoost.energy] at hh
  change Tendsto (fun _ : ℕ => g 0) _ _
  rw [he]
  exact tendsto_const_nhds

theorem tail : WindowTests.tail (counter rules P) := by
  obtain ⟨g,hg,h⟩ := cutoff (f := weight 0) (by unfold weight; simp; exact continuous_const) (by intro; simp [weight])
  exact ⟨0,g,weight 0 0,hg,fun n => Eventually.of_forall fun _ => (h n).le⟩

theorem compare (f : Label) :
    calibrated (counter rules P) (source f) (fun p => ‖fourier f p‖^2) := by
  obtain ⟨g,hg,h⟩ := cutoff (f := fun p => ‖fourier f p‖^2) ((continuous f).norm.pow 2) (fun p => sq_nonneg _)
  refine ⟨g,hg,fun ε hp => Eventually.of_forall fun n => Eventually.of_forall fun k => ?_⟩
  change dist (g n 0) _ ≤ ε
  rw [h,exact_average,mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  change dist (Complex.normSq (source f)) (Complex.normSq (source f)) ≤ ε
  rw [dist_self]
  exact hp.le

def probes : Probes histories rules P 0 where
  adj := id
  conj := star
  reverse _ := reverse
  up _ := 0
  down _ := 0
  rank _ := ⟨0,rfl⟩
  counters _ := counter rules P
  near _ := near rules P
  darkWindows _ := dark rules P
  bound _ := tail rules P
  fourier := fourier
  compare _ := compare rules P

variable {rules P} (s : State ℂ) (hs : approximable rules P s)
  (T : Translates s histories)

def first : Label := (1,0,0)
def second : Label := (0,1,2)

theorem active : 0 < (s.mean (star (source first) * source first)).re := by
  simp [mean,source,first,fourier]

def separated : SpacetimeFields.Tests (field (probes rules P) s hs T) () where
  f _ := first
  g _ := second
  real_f _ := by change star first = first; ext <;> simp [first]
  real_g _ := by change star second = second; ext <;> simp [second]
  separated _ := by change (0:ℂ).re ≠ (2:ℂ).re; norm_num
  J := SpacelikeWindow.test
  W := ⟨fun _ => 1,continuous_const,by simp,rfl⟩
  spectrum k p := by
    change inner ℂ (fourier first p) (fourier second p) =
      1 * transform SpacelikeWindow.test 1 0 (axis 0 0 p)
    simp [first,second,fourier,axis]

end
end FromAxioms.ScalarLaboratory
