import math.SmoothExcitation
import physics.BulkPackets

/-!
# A smooth non-Gaussian probe in the excited sector

Translate the compact bump into the future. It is strictly positive
on a narrow time strip. Comparison with the explicit strip estimate
gives a positive Hilbert norm for the very same test that has a
strictly negative connected fourth moment.
-/
namespace Theory.SmoothExcitation
open QuarticLattice MassiveGreen Finset Filter BulkState BulkDistribution
open BulkSymmetry ForwardShift PositiveTime BulkPackets
open SmoothProbe (bump)
open SmearFourth (Weak)
open PolynomialComparison (X)
open scoped Fin.CommRing InnerProductSpace
noncomputable section
variable {n : ℕ} {t : ℝ} (ht : Weak t)

theorem moments (k : ℕ) : state ht (Φ ht source ^ k) = state ht (Φ ht probe ^ k) := by
  simpa only [source,prod_const,card_univ,Fintype.card_fin] using
    BulkTransport.invariant ht (univ : Finset (Fin k)) (fun _ => probe) (1,0)

theorem strict : state ht (Φ ht source ^ 4) - 3*(state ht (Φ ht source ^ 2))^2 < 0 := by
  rw [moments,moments]
  exact nonGaussian ht

def band := T ht ThinBand.width (field ht ThinBand.sample)

theorem band_value (n : ℕ) : (band ht).val n = X (strip n) := by
  unfold band T
  rw [Motion.sample]
  rfl

theorem band_floor : (1/10000:ℝ)^2/100 ≤ pairing ht (band ht) (band ht) := by
  have e : atom ht ThinBand.word = field ht ThinBand.sample := by
    change center ht (field ht ThinBand.sample ^ 1) = _
    rw [pow_one,center,BulkState.centered,zero_smul,sub_zero]
  unfold band
  rw [symmetry,← ForwardShift.plus,← e]
  exact ThinBand.surviving ht

theorem nonzero : 0 < pairing ht (band ht) (band ht) :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000)^2/100) (band_floor ht)

def Cone (x : algebra ht) : Prop :=
  ∀ᶠ n in QuarticTori.sizes, ∃ f : Site n → ℝ, 0 ≤ f ∧ x.val n = X f

theorem positive {x y : algebra ht} (a : Cone ht x) (b : Cone ht y) :
    0 ≤ pairing ht x y := by
  apply ge_of_tendsto (BulkState.tendsto ht _)
  filter_upwards [(a.and b).filter_mono (SchwingerLimit.refines _)] with n h
  obtain ⟨⟨f,p,e⟩,⟨g,q,u⟩⟩ := h
  let k (i : Site n) := g ((mirror.p n).symm i)
  have w : 0 ≤ k := fun i => q ((mirror.p n).symm i)
  have v : (x * Motion.act ht mirror y).val n = fun z => X f z * X k z := by
    funext z
    change x.val n z * y.val n (mirror.turn z) = _
    rw [e,u]
    unfold X k
    rw [← Equiv.sum_comp (mirror.p n) (fun i => g ((mirror.p n).symm i)*z i)]
    simp only [Equiv.symm_apply_apply]
    rfl
  let P := BulkCorrelations.model n ht
  rw [BulkState.eval,v,← BulkCorrelations.read ht]
  exact PolynomialComparison.pos P le_rfl
    ((PolynomialComparison.insertion P p).poly.mul (PolynomialComparison.insertion P w).poly)

theorem strip_pos : Cone ht (band ht) :=
  Eventually.of_forall fun n => ⟨strip n,fun _ => ThinBand.pos _,band_value ht n⟩

theorem source_pos : Cone ht (Φ ht source) := by
  refine Eventually.of_forall fun n => ⟨coeff source,fun i => ?_,
    funext (BulkDistribution.read ht source n)⟩
  change 0 ≤ coeff source i
  rw [coeff,profile]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg bump.nonneg bump.nonneg)

theorem uniform : ∃ ρ : ℝ, 0 < ρ ∧ ∀ {t : ℝ} (ht : Weak t),
    ρ ≤ pairing ht (Φ ht source) (Φ ht source) := by
  obtain ⟨c,p,h⟩ := dominates
  refine ⟨c * (c * ((1/10000)^2/100)),by positivity,fun {t} ht => ?_⟩
  have d : Cone ht (Φ ht source - c • band ht) := by
    filter_upwards [(eventually_ge_atTop 10000).filter_mono QuarticTori.large] with n hn
    refine ⟨fun j => coeff source j - c*strip n j,fun j => sub_nonneg.mpr (h n hn j),?_⟩
    funext z
    change (smear ht source).val n z - c * (band ht).val n z = _
    rw [BulkDistribution.read,band_value]
    simp only [X,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  have m (y : algebra ht) (b : Cone ht y) :
      c * pairing ht (band ht) y ≤ pairing ht (Φ ht source) y := by
    have r := positive ht d b
    rw [pairing,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul] at r
    exact sub_nonneg.mp r
  have q := (mul_le_mul_of_nonneg_left (band_floor ht) p.le).trans (m _ (strip_pos ht))
  rw [PositiveTime.symm] at q
  exact (mul_le_mul_of_nonneg_left q p.le).trans (m _ (source_pos ht))

theorem survives : 0 < pairing ht (Φ ht source) (Φ ht source) :=
  uniform.choose_spec.1.trans_le (uniform.choose_spec.2 ht)

theorem witness (A : ScalarTransfer.Model ht) :
    BulkPackets.ket A slab ≠ 0 ∧
    ⟪ScalarHamiltonian.vacuum A,BulkPackets.ket A slab⟫_ℂ = 0 ∧
    state ht (Φ ht source ^ 4) - 3*(state ht (Φ ht source ^ 2))^2 < 0 := by
  refine ⟨fun e => ?_,BulkPackets.orthogonal A slab,strict ht⟩
  have k := survives ht
  rw [PlaneReflection.covariance,← BulkPackets.norm A slab,e,norm_zero] at k
  norm_num at k

end
end Theory.SmoothExcitation
