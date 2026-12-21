import math.QuadraticAverages
import math.QuadraticRescale

/-!
# Spatial localization with a variable rate of free motion

A time compression changes the speed of the free packet motion
in the rescaled interval. The same spatial weights can be used at
every speed, including zero.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators PacketLocalization MeasureTheory Filter Topology Galerkin
open PacketFamily (Act Stationary)
open scoped InnerProductSpace ComplexConjugate

variable {H I K Y : Type} [MetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {x : I → H} {α : Act I} {f : Prep I → K}
  (m : Model t x f) (h : Stationary α x)

def scaledAct (α : Act I) (d : ℝ) : Act I where
  change s := α.change (d*s)
  zero i := by rw [mul_zero,α.zero]
  add s u i := by rw [mul_add,α.add]

omit [CompleteSpace H] in
theorem scaledStationary (h : Stationary α x) (d : ℝ) : Stationary (scaledAct α d) x :=
  ⟨fun s => h.invariant (d*s),
    fun i j => (h.regular i j).comp (continuous_const.mul continuous_id)⟩

theorem Model.point_vary (F : Profile x Y) (v : core f) :
    Continuous (fun z : (ℝ × ℝ) × Y =>
      (m.point (F.interaction (scaledStationary h z.1.1)) z.1.2 z.2 v).val) := by
  let legs (z : (ℝ × ℝ) × Y) := α.change (z.1.1 * -z.1.2) ∘ F.legs z.2
  have a (i) : Continuous (fun z => x (legs z i)) := by
    have b := (F.moving_packets h i).comp
      (((continuous_fst.comp continuous_fst).mul
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    simpa only [Function.comp_def,legs,mul_neg,Pi.mul_apply,Pi.neg_apply] using! b
  have c : Continuous (fun z : (ℝ × ℝ) × Y => F.current z.1.2 z.2) :=
    F.regular.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  refine induction (P := fun u => Continuous (fun z : (ℝ × ℝ) × Y =>
    (m.point (F.interaction (scaledStationary h z.1.1)) z.1.2 z.2 u).val)) ?_ ?_ ?_ ?_ v
  · intro p
    simp_rw [m.point_word]
    exact continuous_const.smul ((c.smul (create_cont m (z := legs) a p)).add
      ((Complex.continuous_conj.comp c).smul (destroy_cont (z := legs) a p)))
  · simp only [map_zero,Submodule.coe_zero]
    exact continuous_const
  · intro y z p q
    simp only [map_add,Submodule.coe_add]
    exact p.add q
  intro r y p
  simp only [map_smul,Submodule.coe_smul_of_tower]
  exact continuous_const.smul p

variable (J : Pulse I) {L : Y → Fin 2 → I} (c : ∀ i, Continuous fun y => x (L y i))
  [MeasurableSpace Y] {μ : Measure Y} {a : Fin J.n → Y} (w : ∀ j, Weights μ (a j))

theorem Model.point_scale {d : ℝ} (p : 0 < d) (n : ℕ) (s : ℝ) (y : Y) (v : core f) :
    d • (m.point (((J.compress p).localized c w n).interaction h) (d*s) y v).val =
      (m.point ((J.localized c w n).interaction (scaledStationary h d)) s y v).val := by
  have eq : ((J.compress p).localized c w n).current (d*s) y =
      ((d⁻¹:ℝ):ℂ) * (J.localized c w n).current s y := by
    simp only [Pulse.localized,Pulse.compress,mul_div_cancel_left₀ _ p.ne',Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine induction (P := fun z => d •
    (m.point (((J.compress p).localized c w n).interaction h) (d*s) y z).val =
      (m.point ((J.localized c w n).interaction (scaledStationary h d)) s y z).val)
      ?_ ?_ ?_ ?_ v
  · intro q
    rw [m.point_word,m.point_word,smul_comm d Complex.I,← Complex.coe_smul]
    have r : (d:ℂ) ≠ 0 := by exact_mod_cast p.ne'
    simp only [Profile.interaction,eq,map_mul,Complex.conj_ofReal,scaledAct,mul_neg,
      smul_add,smul_smul,Complex.ofReal_inv,map_inv₀,mul_inv_cancel_left₀ r]
    rfl
  · simp
  · intro u z b k
    simp only [map_add,Submodule.coe_add,smul_add,b,k]
  intro r z b
  simp only [map_smul,Submodule.coe_smul_of_tower,smul_comm d r,b]

variable [CompleteSpace K] [BorelSpace Y] [IsProbabilityMeasure μ]

theorem Model.local_rescale {d : ℝ} (p : 0 < d) (n : ℕ) (s u : ℝ) (v : K) :
    m.distributed (((J.compress p).localized c w n).interaction h) μ (d*s) (d*u) v =
      m.distributed ((J.localized c w n).interaction (scaledStationary h d)) μ s u v := by
  let F := ((J.compress p).localized c w n).interaction h
  let G := (J.localized c w n).interaction (scaledStationary h d)
  let ψ := fun r => m.distributed F μ (d*s) (d*r) v
  have e (r : ℝ) (z : core f) :
      d • m.integrated F μ (d*r) z = m.integrated G μ r z := by
    rw [Model.integrated,Model.integrated,← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun y => m.point_scale h J c w p n r y z)
  have b : Equation (m.integrated G μ) ψ := by
    intro z r
    have a := ((m.complete_law F μ).solves (d*s) v z (d*r)).scomp r ((hasDerivAt_id' r).const_mul d)
    rw [← e]
    rw [← Complex.coe_smul,inner_smul_right]
    simpa only [mul_one,Complex.real_smul] using! a
  have k : Bounded ψ := ⟨_,norm_nonneg v,fun r => (m.complete_law F μ).short (d*s) v (d*r)⟩
  exact congrFun ((m.complete_law G μ).identify s b k ((m.complete_law F μ).initial (d*s) v)) u

end
end Theory.QuadraticWords
