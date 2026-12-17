import FromAxioms.HeatWords
import FromAxioms.SlabMoments
import FromAxioms.PacketUniqueness

/-!
# The complex time semigroup

The real unitary group commutes with the heat semigroup. Continue
the heat commutation identity in one variable and take strong limits
on the real axis. The resulting closed-half-plane operators add their
times and taking adjoints reflects the real coordinate.
-/
namespace FromAxioms.ComplexClock
open Filter Topology Complex
open ScalarHamiltonian (K realTime flow vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht)

def E (z : ℂ) := HeatWords.evolve (flow A) (realTime A) z

theorem imaginary (s : ℝ) (x : K A) :
    E A (-(s:ℂ)*I) x = (flow A).T s x := by
  change (realTime A).U _ ((flow A).T _ x) = _
  simp [(realTime A).zero]

theorem real (r : ℝ) (x : K A) : E A r x = (realTime A).U r x := by
  change (realTime A).U _ ((flow A).T _ x) = _
  simp [(flow A).zero]

theorem zero (x : K A) : E A 0 x = x := by
  simpa only [ofReal_zero,(realTime A).zero] using real A 0 x

theorem stationary (z : ℂ) : E A z (vacuum A) = vacuum A := by
  change (realTime A).U _ ((flow A).T _ (vacuum A)) = _
  rw [ScalarHamiltonian.fixed,ScalarHamiltonian.stationary]

theorem cont (x : K A) : Continuous (fun z => E A z x) :=
  HeatInsertions.incoming_cont (flow A) (realTime A) x

theorem diff (x : K A) : DifferentiableOn ℂ (fun z => E A z x) HeatBoundary.lower :=
  HeatInsertions.in_diff (flow A) (realTime A) (SlabMoments.bounded A)
    (ScalarHamiltonian.generates A) x

theorem commute {s : ℝ} (p : 0 ≤ s) (r : ℝ) (x : K A) :
    (flow A).T s ((realTime A).U r x) = (realTime A).U r ((flow A).T s x) := by
  let T := (flow A).T s
  have e (z : ℂ) (hz : z.im < 0) : T (E A z x) = E A z (T x) := by
    apply ext_inner_left ℂ
    intro u
    have a := (innerSL ℂ u).differentiable.comp_differentiableOn
      (T.differentiable.comp_differentiableOn (diff A x))
    have b := (innerSL ℂ u).differentiable.comp_differentiableOn (diff A (T x))
    refine PacketUniqueness.identity a b (fun y hy => ?_) (show z ∈ HeatBoundary.lower from hz)
    simp only [Function.comp_apply,PacketUniqueness.axis,imaginary,T]
    refine congrArg (innerSL ℂ u) ?_
    exact ((flow A).add s y p hy.le x).symm.trans
      ((congrArg (fun v => (flow A).T v x) (add_comm s y)).trans ((flow A).add y s hy.le p x))
  have c : Tendsto (fun y : ℝ => (r:ℂ)-y*I) (𝓝[>] 0) (𝓝 (r:ℂ)) := by
    have a : Continuous (fun y : ℝ => (r:ℂ)-y*I) := by fun_prop
    simpa using (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  rw [← real A r x,← real A r ((flow A).T s x)]
  refine tendsto_nhds_unique ((T.continuous.tendsto _).comp (((cont A x).tendsto _).comp c))
    ((((cont A (T x)).tendsto _).comp c).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (e _ (by simpa using (show 0 < y from hy))).symm

def mirror (z : ℂ) := -conj z

@[simp] theorem mirror_im (z : ℂ) : (mirror z).im = z.im := by simp [mirror]
@[simp] theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z := by simp [mirror]

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (F : HeatGenerator.Flow H) (U : Stone.Flow H)
  (h : ∀ {s : ℝ}, 0 ≤ s → ∀ r x, F.T s (U.U r x) = U.U r (F.T s x))

include h in
private theorem evolve_add {z w : ℂ} (p : z.im ≤ 0) (q : w.im ≤ 0) (x : H) :
    HeatWords.evolve F U (z+w) x = HeatWords.evolve F U z (HeatWords.evolve F U w x) := by
  change U.U (z+w).re (F.T (-(z+w).im) x) =
    U.U z.re (F.T (-z.im) (U.U w.re (F.T (-w.im) x)))
  rw [add_re,add_im,neg_add,U.add,F.add _ _ (neg_nonneg.mpr p) (neg_nonneg.mpr q),
    h (neg_nonneg.mpr p)]

include h in
private theorem evolve_adjoint {z : ℂ} (p : z.im ≤ 0) (x y : H) :
    ⟪HeatWords.evolve F U z x,y⟫_ℂ = ⟪x,HeatWords.evolve F U (mirror z) y⟫_ℂ := by
  change ⟪U.U z.re (F.T (-z.im) x),y⟫_ℂ = ⟪x,U.U (mirror z).re (F.T (-(mirror z).im) y)⟫_ℂ
  rw [mirror_im,show (mirror z).re = -z.re by simp [mirror],
    ← h (neg_nonneg.mpr p) (-z.re) y,← F.symm,Stone.move,neg_neg]
end

theorem add {z w : ℂ} (p : z.im ≤ 0) (q : w.im ≤ 0) (x : K A) :
    E A (z+w) x = E A z (E A w x) :=
  evolve_add (flow A) (realTime A) (commute A) p q x

theorem adjoint {z : ℂ} (p : z.im ≤ 0) (x y : K A) :
    ⟪E A z x,y⟫_ℂ = ⟪x,E A (mirror z) y⟫_ℂ :=
  evolve_adjoint (flow A) (realTime A) (commute A) p x y

end
end FromAxioms.ComplexClock
