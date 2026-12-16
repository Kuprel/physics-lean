import FromAxioms.BulkPackets

/-!
# A smooth non-Gaussian probe in the excited sector

Translate the compact bump into the future. It is strictly positive
on a narrow time strip. Comparison with the explicit strip estimate
gives a positive Hilbert norm for the very same test that has a
strictly negative connected fourth moment.
-/
namespace FromAxioms.SmoothExcitation
open QuarticLattice MassiveGreen Finset Filter BulkState BulkDistribution
open BulkSymmetry ForwardShift PositiveTime BulkPackets
open SmoothProbe (bump)
open SmearFourth (Weak)
open PolynomialComparison (X)
open scoped Fin.CommRing InnerProductSpace
noncomputable section
variable {n : ℕ} {t : ℝ} (ht : Weak t)

def source := BulkTransport.translate (1,0) probe

theorem profile (z : Plane) : source z = bump (z.1-3/2) * bump (z.2-1/2) := by
  change bump ((z.1-1)-1/2) * bump ((z.2-0)-1/2) = _
  rw [sub_zero,show z.1-1-1/2 = z.1-3/2 by ring]

theorem slab : Slab source := by
  refine ⟨3,fun z h => ?_⟩
  have k : |z.1-3/2| < 3/2 := by
    by_contra! p
    exact h (by rw [profile,bump.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact p),zero_mul])
  norm_num
  obtain ⟨a,b⟩ := abs_lt.mp k
  constructor <;> linarith only [a,b]

theorem moments (k : ℕ) : state ht (Φ ht source ^ k) = state ht (Φ ht probe ^ k) := by
  simpa only [source,prod_const,card_univ,Fintype.card_fin] using
    BulkTransport.invariant ht (univ : Finset (Fin k)) (fun _ => probe) (1,0)

theorem strict : state ht (Φ ht source ^ 4) - 3*(state ht (Φ ht source ^ 2))^2 < 0 := by
  rw [moments,moments]
  exact nonGaussian ht

theorem floor : ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 1/10000 ≤ u → u ≤ 1 → c ≤ bump (u-3/2) := by
  have h : Continuous (fun u : ℝ => bump (u-3/2)) := bump.continuous.comp (by fun_prop)
  obtain ⟨u,⟨a,b⟩,m⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1/10000:ℝ) ≤ 1)) h.continuousOn
  refine ⟨_,bump.pos_of_mem_ball (x := u-3/2) ?_,fun v p q => m ⟨p,q⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  change |u-3/2| < 3/2
  exact abs_lt.mpr ⟨by linarith only [a],by linarith only [b]⟩

theorem support (hn : 10000 ≤ n) (a : ThinBand.Strip n) :
    let j := (tick ThinBand.width).p n (ThinBand.emb n a)
    1/10000 ≤ coord j.1 ∧ coord j.1 ≤ 1 ∧ 0 ≤ coord j.2 ∧ coord j.2 ≤ 1 := by
  intro j
  have u := ThinBand.small n
  have h : 4*(n+1) ≤ (n+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
  have p : (ThinBand.emb n a).1.val < ThinBand.width n := a.1.isLt
  have q : j.1.val = (ThinBand.emb n a).1.val + ThinBand.width n :=
    ForwardShift.time ThinBand.width (ThinBand.emb n a) (by omega)
  have r : j.2.val < n+1 := by
    change ((ThinBand.emb n a).2 + 0).val < _
    rw [add_zero]
    exact a.2.isLt
  rw [coord,coord,if_pos (by omega),if_pos (by omega)]
  have sp := (spacing_pos n).le
  have v : (j.1.val:ℝ) ≤ 2*(ThinBand.width n:ℝ) := by exact_mod_cast (show
    j.1.val ≤ 2*ThinBand.width n by omega)
  have w : (j.2.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast r.le
  refine ⟨(ThinBand.lower n).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show ThinBand.width n ≤ j.1.val by omega)) sp),?_,mul_nonneg (Nat.cast_nonneg _) sp,?_⟩
  · have b := ThinBand.upper hn
    unfold ThinBand.size at b
    linarith only [b,mul_le_mul_of_nonneg_right v sp]
  exact (mul_le_mul_of_nonneg_right w sp).trans_eq (mul_inv_cancel₀ (by positivity))

def strip (n : ℕ) (j : Site n) := ThinBand.f n (((tick ThinBand.width).p n).symm j)

theorem dominates : ∃ c : ℝ, 0 < c ∧ ∀ n, 10000 ≤ n → ∀ j : Site n,
    c*strip n j ≤ coeff source j := by
  obtain ⟨c,hc,m⟩ := floor
  refine ⟨c,hc,fun n hn j => ?_⟩
  obtain ⟨i,rfl⟩ := ((tick ThinBand.width).p n).surjective j
  rw [strip,Equiv.symm_apply_apply,ThinBand.f,coeff,profile]
  split
  next h =>
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    obtain ⟨u,v,w,z⟩ := support hn a
    let j := (tick ThinBand.width).p n (ThinBand.emb n a)
    have h2 : |(point j).2-1/2| ≤ 1/2 := by
      change |coord j.2-1/2| ≤ 1/2
      rw [abs_le]; unfold j
      constructor <;> linarith only [w,z]
    rw [SmoothProbe.full _ h2,mul_one,mul_comm c]
    exact mul_le_mul_of_nonneg_left (m _ u v) (sq_nonneg _)
  rw [mul_zero]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg bump.nonneg bump.nonneg)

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
end FromAxioms.SmoothExcitation
