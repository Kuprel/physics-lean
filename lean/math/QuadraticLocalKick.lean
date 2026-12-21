import math.QuadraticLocalClock
import math.QuadraticLocalLimit
import math.QuadraticKick

/-!
# Simultaneous localization in time and in packet space

The pulse duration may tend to zero at any rate relative to the spatial
radius. Only the integral of the weight in space is fixed. All pairs
are allowed to move during the pulse under the given free flow.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators PacketLocalization MeasureTheory Filter Topology Set
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {H I K Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {t : ℂ} {x : I → H} {α : Act I} {f : Prep I → K}
  (m : Model t x f) (h : Stationary α x) (J : Pulse I) {L : Y → Fin 2 → I}
  (c : ∀ i, Continuous fun y => x (L y i))
  {a : Fin J.n → Y} (e : ∀ j, L (a j) = J.legs j)
  {μ : Measure Y} [IsProbabilityMeasure μ] (w : ∀ j, Weights μ (a j))
  {d : ℕ → ℝ} (b : Tendsto d atTop (𝓝 0))

include e b in
theorem Model.joint_tests (s : ℝ) (v : core f) :
    Tendsto (fun z : ℕ × ℝ => m.integrated
      ((J.localized c w z.1).interaction (scaledStationary h (d z.1))) μ z.2 v)
      (atTop ×ˢ 𝓝 s) (𝓝 (m.test (J.path (scaledStationary h 0)) s v).val) := by
  simp_rw [m.averages,m.point_sum (scaledStationary h 0) J c e]
  apply tendsto_finsetSum _ fun j _ => ?_
  have u := (w j).joint (f := fun z : ℝ × ℝ => fun y =>
      (m.point ((J.component c j).interaction (scaledStationary h z.1)) z.2 y v).val)
    (m.point_vary h (J.component c j) v) (0,s)
  exact u.comp (tendsto_fst.prodMk ((b.comp tendsto_fst).prodMk_nhds tendsto_snd))

include e b in
theorem Model.joint_windows {C : Set (ℝ × ℝ × K)} (k : IsCompact C) :
    TendstoUniformlyOn (fun n z =>
      m.distributed ((J.localized c w n).interaction (scaledStationary h (d n))) μ
        z.1 z.2.1 z.2.2)
      (fun z => m.propagator (J.path (scaledStationary h 0)) z.1 z.2.1 z.2.2) atTop C :=
  m.distributed_limit (fun n => (J.localized c w n).interaction (scaledStationary h (d n)))
    μ (J.path (scaledStationary h 0)) (m.joint_tests h J c e w b) k

omit [CompleteSpace K] [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
theorem Pulse.stopped : J.path (scaledStationary h 0) = J.slow h 0 := by
  have eq : (J.path (scaledStationary h 0)).legs = (J.slow h 0).legs := by
    funext s j i
    simp [Pulse.path,Pulse.slow,scaledAct]
  unfold Pulse.path Pulse.slow
  congr 1

include e b in
theorem Model.joint_scatter (p : ∀ n, 0 < d n) {R : ℝ} (r : CompactDrive.Covers J.profile R)
    (v : K) :
    Tendsto (fun n => m.continuumScatter h μ ((J.compress (p n)).localized c w n) v)
      atTop (𝓝 (m.propagator (J.slow h 0) (-R) R v)) := by
  rw [← J.stopped h]
  refine ((m.joint_windows h J c e w b (isCompact_singleton (x := (-R,R,v)))).tendsto_at
    (mem_singleton _)).congr ?_
  intro n
  rw [m.continuumWindow h μ _ ((J.compress (p n)).localized_covers c w
    (J.cover_smaller r (p n)) n),← mul_neg,m.local_rescale h J c w (p n)]

variable (j : Smear I) {a' : Fin j.n → Y} (e' : ∀ l, L (a' l) = j.legs l)
  (w' : ∀ l, Weights μ (a' l))

include e' b in
theorem Model.local_kick (p : ∀ n, 0 < d n) (u : ℝ) (v : K) :
    Tendsto (fun n => m.continuumScatter h μ
      (((j.kick u).compress (p n)).localized c w' n) v)
      atTop (𝓝 ((m.rotation j).U u v)) := by
  rw [← m.frozen j u h v]
  exact m.joint_scatter h (j.kick u) c e' w' b p (j.support u) v

end
end Theory.QuadraticWords
