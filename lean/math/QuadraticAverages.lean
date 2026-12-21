import math.QuadraticLocalization

/-!
# Convergence of localized currents on the entire word span

The conjugate terms in the generator use the same spatial weights
as the creation terms. Splitting them before taking the integral
also works for overlapping supports and repeated packet pairs.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators PacketLocalization MeasureTheory Filter Topology
open PacketFamily (Act Stationary)
open scoped InnerProductSpace ComplexConjugate

variable {H I K Y : Type} [MetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {x : I → H} {α : Act I} {f : Prep I → K}
  (m : Model t x f) (h : Stationary α x) (J : Pulse I) {L : Y → Fin 2 → I}
  (c : ∀ i, Continuous fun y => x (L y i))
  {a : Fin J.n → Y} (e : ∀ j, L (a j) = J.legs j)

include e in
theorem Model.point_sum (s : ℝ) (v : core f) :
    (m.test (J.path h) s v).val =
      ∑ j, (m.point ((J.component c j).interaction h) s (a j) v).val := by
  refine induction (P := fun w => (m.test (J.path h) s w).val =
    ∑ j, (m.point ((J.component c j).interaction h) s (a j) w).val) ?_ ?_ ?_ ?_ v
  · intro p
    rw [m.on_word,insertions,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [m.point_word]
    simp only [Pulse.path,Profile.interaction,Pulse.component,e]
  · simp
  · intro y z p q
    simp only [map_add,Submodule.coe_add,Finset.sum_add_distrib,p,q]
  intro r y p
  simp only [map_smul,Submodule.coe_smul_of_tower,p,Finset.smul_sum]

variable [MeasurableSpace Y] {μ : Measure Y} (w : ∀ j, Weights μ (a j))

theorem Model.point_localized (s : ℝ) (n : ℕ) (y : Y) (v : core f) :
    (m.point ((J.localized c w n).interaction h) s y v).val =
      ∑ j, (w j).val n y • (m.point ((J.component c j).interaction h) s y v).val := by
  refine induction (P := fun z => (m.point ((J.localized c w n).interaction h) s y z).val =
    ∑ j, (w j).val n y • (m.point ((J.component c j).interaction h) s y z).val) ?_ ?_ ?_ ?_ v
  · intro p
    simp only [m.point_word,Profile.interaction,Pulse.localized,Pulse.component,
      map_sum,Finset.sum_smul,← Finset.sum_add_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm ((w j).val n y) Complex.I,← Complex.coe_smul]
    simp only [smul_add,smul_smul,map_mul,Complex.conj_ofReal]
  · simp
  · intro u z p q
    simp only [map_add,Submodule.coe_add,smul_add,Finset.sum_add_distrib,p,q]
  intro r z p
  simp only [map_smul,Submodule.coe_smul_of_tower,p,Finset.smul_sum,smul_comm r ((w _).val _ _)]

variable [CompleteSpace K] [BorelSpace Y] [IsProbabilityMeasure μ]

omit [CompleteSpace H] [CompleteSpace K] in
theorem integrate_split (F : Y → K) (A : Fin J.n → ℝ → Y → K)
    (b : ∀ j, Continuous (Function.uncurry (A j))) (s : ℝ) (n : ℕ)
    (p : ∀ y, F y = ∑ j, (w j).val n y • A j s y) :
    (∫ y, F y ∂μ) = ∑ j, ∫ y, (w j).val n y • A j s y ∂μ := by
  rw [funext p]
  apply integral_finsetSum
  intro j _
  have u : Continuous (fun y => A j s y) := (b j).comp (continuous_const.prodMk continuous_id)
  exact ((w j).regular n |>.smul u).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [CompleteSpace K] in
theorem Model.averages (s : ℝ) (n : ℕ) (v : core f) :
    m.integrated ((J.localized c w n).interaction h) μ s v =
      ∑ j, ∫ y, (w j).val n y • (m.point ((J.component c j).interaction h) s y v).val ∂μ := by
  exact integrate_split J w (fun y => (m.point ((J.localized c w n).interaction h) s y v).val)
    (fun j r y => (m.point ((J.component c j).interaction h) r y v).val)
    (fun j => m.point_continuous ((J.component c j).interaction h) v) s n
    (fun y => m.point_localized h J c w s n y v)

include e in
theorem Model.localized_tests (s : ℝ) (v : core f) :
    Tendsto (fun z : ℕ × ℝ => m.integrated ((J.localized c w z.1).interaction h) μ z.2 v)
      (atTop ×ˢ 𝓝 s) (𝓝 (m.test (J.path h) s v).val) := by
  simp_rw [m.averages,m.point_sum h J c e]
  exact tendsto_finsetSum _ fun j _ =>
    (w j).joint (f := fun r y => (m.point ((J.component c j).interaction h) r y v).val)
      (m.point_continuous _ _) s

end
end Theory.QuadraticWords
