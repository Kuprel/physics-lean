import FromAxioms.OrbitTransform

/-!
# The orbit transform is onto

The spectral pieces of regular packets span the starting Hilbert space
by irreducibility. Their waves span the full space of square-integrable
sections. For the latter, test against all momentum windows, then use
a countable dense set of frames. The proof does not assume a finite
number of polarizations or separability of the recovered fiber.
-/

namespace FromAxioms.OrbitUnitary
open MeasureTheory Filter SpinFrame SpinPoincare Wigner FrameChange
open HaarOrbit SharpMass ShellDensity OrbitValue LittleFiber FiberForm
open MomentumProjection BorelFrames FromAxioms.RegularSpace OrbitTransform
open CyclicIsometry RegularPacket
open scoped ENNReal
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} (O : Orbit h)

theorem starting : Total (original (O := O)) := by
  let S : Submodule ℂ H :=
    { carrier := {v | ∀ i : Index O, inner ℂ (original i) v = 0}
      zero_mem' := by simp
      add_mem' := fun {_ _} hx hy i => by rw [inner_add_right,hx,hy,zero_add]
      smul_mem' := fun a x hx i => by rw [inner_smul_right,hx,mul_zero] }
  have c : IsClosed (S : Set H) := by
    change IsClosed {v | ∀ i : Index O, inner ℂ (original i) v = 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have sp (A : Spinor) (x : H) (hx : x ∈ S) : R U A x ∈ S := by
    rintro ⟨⟨s,hs⟩,y⟩
    have t := hx (⟨_,(move A).continuous.measurable hs⟩,act O A⁻¹ y)
    have e : R U A (R U A⁻¹ y.val) = y.val := by rw [RegularPacket.R_mul,mul_inv_cancel,R_one]
    change inner ℂ (P (data h) hs y.val) (R U A x) = 0
    rw [← e,R,Imprimitivity.covariant,(U _).inner_map_map]
    exact t
  have pr (s : Set Four) (hs : MeasurableSet s) (x : H) (hx : x ∈ S) :
      P (data h) hs x ∈ S := by
    rintro ⟨⟨t,ht⟩,y⟩
    have a : inner ℂ (P (data h) hs (P (data h) ht y.val)) x =
        inner ℂ (P (data h) ht y.val) (P (data h) hs x) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (self_adjoint (data h) hs)) _ _
    rw [intersection] at a
    exact a.symm.trans (hx (⟨_,hs.inter ht⟩,y))
  have ne : S ≠ ⊤ := by
    intro top
    obtain ⟨x,hx,n⟩ := exists_packet O
    have b : x ∈ S := top.symm ▸ Submodule.mem_top
    have v : inner ℂ (P (data h) MeasurableSet.univ x) x = 0 :=
      b (⟨_,MeasurableSet.univ⟩,⟨x,hx⟩)
    rw [univ] at v
    exact n (inner_self_eq_zero.mp v)
  have bot := (Imprimitivity.irreducible h S c sp pr).resolve_right ne
  intro x hx
  have v : x ∈ S := hx
  rwa [bot,Submodule.mem_bot] at v

variable {O} {k : Shell O.mass} (L : Section k)

theorem local_zero (f : Waves L) (orth : ∀ i, inner ℂ (modelVector L i) f = 0)
    (x : space O) : ∀ᵐ p ∂O.measure, inner ℂ (wave L x p) (f p) = 0 := by
  have int : Integrable (fun p => inner ℂ (wave L x p) (f p)) O.measure := by
    refine (L2.integrable_inner ((square_integrable L x).toLp _) f).congr ?_
    filter_upwards [(square_integrable L x).coeFn_toLp] with p hp
    rw [hp]
  apply int.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  obtain ⟨t,ht,rfl⟩ := hs
  have q := orth (⟨t,ht⟩,x)
  rw [L2.inner_def] at q
  rw [← integral_indicator (continuous_momentum.measurable ht),← q]
  apply integral_congr_ae
  filter_upwards [sample L (⟨t,ht⟩,x)] with p hp
  rw [hp]
  by_cases e : p.momentum ∈ t <;> simp [Set.indicator,e]

theorem constant_zero (f : Waves L) (orth : ∀ i, inner ℂ (modelVector L i) f = 0)
    (x : space O) : ∀ᵐ p ∂O.measure, inner ℂ (evaluate L x) (f p) = 0 := by
  let a := TopologicalSpace.denseSeq Spinor
  have all := ae_all_iff.mpr fun n => local_zero L f orth (act O (a n) x)
  filter_upwards [all] with p hp
  have c : Continuous (fun A => wave L (act O A x) p) := by
    have eq (A : Spinor) : wave L (act O A x) p = evaluate L (act O ((L.frame p)⁻¹ * A) x) := by
      rw [map_mul,Module.End.mul_apply]
      rfl
    simp_rw [eq]
    exact (continuous_vector L x).comp (continuous_const.mul continuous_id)
  have eq : (fun A => inner ℂ (wave L (act O A x) p) (f p)) = fun _ => 0 :=
    (TopologicalSpace.denseRange_denseSeq Spinor).equalizer (c.inner continuous_const)
      continuous_const (funext hp)
  have r := congrFun eq (L.frame p)
  change inner ℂ (evaluate L (act O (L.frame p)⁻¹ (act O (L.frame p) x))) (f p) = 0 at r
  rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at r

theorem target : Total (modelVector L) := by
  intro f orth
  have int (s) (_ : MeasurableSet s) (fin : O.measure s < ∞) : IntegrableOn (⇑f) s O.measure := by
    let : IsFiniteMeasure (O.measure.restrict s) := isFiniteMeasure_restrict.mpr fin.ne
    exact ((Lp.memLp f).restrict s).integrable (by norm_num)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply Lp.ae_eq_zero_of_forall_setIntegral_eq_zero _ (by norm_num) (by norm_num) int
  intro s hs fin
  apply GramCompletion.total (model L)
  intro x
  rw [← integral_inner (int s hs fin)]
  exact integral_eq_zero_of_ae (ae_restrict_of_ae (constant_zero L f orth x))

theorem onto : ∃ T : H ≃ₗᵢ[ℂ] Waves L, ∀ i, T (original i) = modelVector L i := by
  obtain ⟨F,law⟩ := extension _ _ (starting O) (gram L)
  have top := full (target L) (S := LinearMap.range F.toLinearMap)
    F.isometry.isClosedEmbedding.isClosed_range (fun i => ⟨original i,law i⟩)
  exact ⟨LinearIsometryEquiv.ofSurjective F (LinearMap.range_eq_top.mp top),law⟩

def transform := (onto L).choose

theorem apply (i : Index O) : transform L (original i) = modelVector L i := (onto L).choose_spec i

end
end FromAxioms.OrbitUnitary
