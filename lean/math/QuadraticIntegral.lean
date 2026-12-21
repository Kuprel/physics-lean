import math.QuadraticDistribution

/-!
# The integrated generator on the algebraic test domain

Integrate the actual action in Hilbert norm. The result may leave
the word span. All relations among word vectors are preserved.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators Galerkin MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {H I K Y : Type} [MetricSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {x : I → H} {f : Prep I → K} (m : Model t x f) (F : Density x Y)

def Model.point (s : ℝ) (y : Y) : Module.End ℂ (core f) :=
  Complex.I • (symmetric (fun _ : Unit => F.legs s y) (fun _ => F.amplitude s y)
    m.total m.realizes).action

theorem Model.point_word (s : ℝ) (y : Y) (p : Prep I) :
    (m.point F s y (input f p)).val = Complex.I •
      (F.amplitude s y • create (F.legs s y) f p +
       conj (F.amplitude s y) • annihilate t x (F.legs s y) f p) := by
  rw [Model.point,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    SymmetricCore.marked,insertions,Fintype.sum_unique]

theorem Model.point_continuous (v : core f) :
    Continuous (fun z : ℝ × Y => (m.point F z.1 z.2 v).val) := by
  refine induction (P := fun w => Continuous (fun z : ℝ × Y => (m.point F z.1 z.2 w).val))
    ?_ ?_ ?_ ?_ v
  · intro p
    simp_rw [m.point_word]
    exact continuous_const.smul ((F.continuous_amplitude.smul
      (create_cont m (z := fun z : ℝ × Y => F.legs z.1 z.2) F.continuous_legs p)).add
        ((Complex.continuous_conj.comp F.continuous_amplitude).smul
          (destroy_cont (z := fun z : ℝ × Y => F.legs z.1 z.2) F.continuous_legs p)))
  · simp only [map_zero,Submodule.coe_zero]
    exact continuous_const
  · intro y z p q
    simp only [map_add,Submodule.coe_add]
    exact p.add q
  intro c y p
  simp only [map_smul,Submodule.coe_smul_of_tower]
  exact continuous_const.smul p

variable [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem Model.quadrature (P : SimpleFunc Y Y) (s : ℝ) (v : core f) :
    (m.test (F.sample μ P) s v).val =
      ∑ i, PacketQuadrature.weight μ P i • (m.point F s i.val v).val := by
  refine induction (P := fun w => (m.test (F.sample μ P) s w).val =
    ∑ i, PacketQuadrature.weight μ P i • (m.point F s i.val w).val) ?_ ?_ ?_ ?_ v
  · intro p
    rw [m.on_word,insertions,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [m.point_word,smul_comm (PacketQuadrature.weight μ P i) Complex.I,← Complex.coe_smul]
    simp only [Density.sample,smul_add,smul_smul,map_mul,Complex.conj_ofReal]
  · simp
  · intro y z p q
    simp only [map_add,Submodule.coe_add,smul_add,Finset.sum_add_distrib,p,q]
  intro c y p
  simp only [map_smul,Submodule.coe_smul_of_tower,p,Finset.smul_sum,smul_comm c (PacketQuadrature.weight _ _ _)]

variable [CompleteSpace K] [CompactSpace Y]

def Model.integrated (s : ℝ) (v : core f) : K := ∫ y, (m.point F s y v).val ∂μ

theorem Model.sampling {R : ℕ → SimpleFunc Y Y}
    (a : ∀ᵐ y ∂μ, Tendsto (fun n => R n y) atTop (𝓝 y)) :
    Joint atTop (fun i => m.test (F.sample μ (R i))) (m.integrated F μ) := by
  intro s v
  simp_rw [m.quadrature]
  exact PacketQuadrature.joint μ a (f := fun r y => (m.point F r y v).val)
    (m.point_continuous F v) s

end
end Theory.QuadraticWords
