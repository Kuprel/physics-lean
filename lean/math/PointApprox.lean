import math.PointSimple

/-!
# Bounded measurable functions of a spectral variable

Approximation inside the unit interval gives a contraction on the
Hilbert space by completeness. The approximation is strong on each vector.
-/
namespace Theory.PointSpectrum
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory WilsonSpectrum
open scoped InnerProductSpace Classical

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : Resolution X H} {s t : Set X} {μ : Measure X}

structure Weight (X : Type) [MeasurableSpace X] where
  val : X → ℝ
  meas : Measurable val
  mem : ∀ x, val x ∈ Icc (0:ℝ) 1

def Weight.step (w : Weight X) :=
  SimpleFunc.approxOn w.val w.meas (Icc (0:ℝ) 1) 0 ⟨le_rfl,zero_le_one⟩

theorem Weight.limit (w : Weight X) (x : X) :
    Tendsto (fun n => w.step n x) atTop (𝓝 (w.val x)) :=
  SimpleFunc.tendsto_approxOn (s:=Icc (0:ℝ) 1) (y₀:=0) w.meas ⟨le_rfl,zero_le_one⟩ (subset_closure (w.mem x))

theorem Weight.bound (w : Weight X) (x : X) (n : ℕ) :
    ‖w.step n x‖ ≤ 1 := by
  have e : w.step n x ∈ Icc (0:ℝ) 1 := SimpleFunc.approxOn_mem ..
  rw [Real.norm_eq_abs,abs_of_nonneg e.1]
  exact e.2

theorem Weight.pairs (w : Weight X) [IsFiniteMeasure μ] {I : Type} {l : Filter I}
    [l.IsCountablyGenerated] {f g : I → ℕ} (a : Tendsto f l atTop) (b : Tendsto g l atTop) :
    Tendsto (fun i => ∫ x, w.step (g i) x * w.step (f i) x ∂μ)
      l (𝓝 (∫ x, (w.val x)^2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun i => ((w.step _).measurable.mul (w.step _).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun x => ?_)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · rw [norm_mul]
    exact mul_le_one₀ (w.bound _ _) (norm_nonneg _) (w.bound _ _)
  · rw [sq]
    exact ((w.limit x).comp b).mul ((w.limit x).comp a)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem cauchy_of_squares {v : ℕ → H}
    (h : Tendsto (fun n : ℕ × ℕ => ‖v n.1 - v n.2‖^2) atTop (𝓝 0)) :
    CauchySeq v := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

theorem Valid.product (d : Valid P) (v : H) (f g : SimpleFunc X ℝ) :
    ⟪action P f v,action P g v⟫_ℂ = ↑(∫ x, g x * f x ∂P.diag v) := by
  simpa only [d.full,ContinuousLinearMap.id_apply,Measure.restrict_univ] using
    pairing d MeasurableSet.univ v f g

theorem Valid.size (d : Valid P) (v : H) (f : SimpleFunc X ℝ) :
    ‖action P f v‖^2 = ∫ x, f x * f x ∂P.diag v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← d.product,inner_self_eq_norm_sq_to_K]
  rfl

theorem Valid.cauchy (d : Valid P) (w : Weight X) (v : H) :
    CauchySeq fun n => action P (w.step n) v := by
  let := d.finite v
  have a : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have b : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have z := ((w.pairs (μ:=P.diag v) a a).sub
    ((w.pairs (μ:=P.diag v) a b).const_mul 2)).add (w.pairs (μ:=P.diag v) b b)
  have e (x : ℝ) : x - 2*x + x = 0 := by ring
  rw [e] at z
  apply cauchy_of_squares
  refine z.congr fun n => ?_
  rw [norm_sub_sq (𝕜:=ℂ),d.size,d.size,d.product]
  rfl

def Valid.apply (d : Valid P) (w : Weight X) (v : H) : H :=
  (cauchySeq_tendsto_of_complete (d.cauchy w v)).choose

theorem Valid.tends (d : Valid P) (w : Weight X) (v : H) :
    Tendsto (fun n => action P (w.step n) v) atTop (𝓝 (d.apply w v)) :=
  (cauchySeq_tendsto_of_complete (d.cauchy w v)).choose_spec

end
end Theory.PointSpectrum
