import FromAxioms.PlaneReflection
import FromAxioms.ScalarBoundary

/-!
# From signed continuum tests to the scalar Hamiltonian

For a Schwartz source in a finite forward time slab the reflected vector
itself is regular. Its positive-time matrix elements are the continuum
Schwinger correlations. No time offset is needed for the boundary value.
-/
namespace FromAxioms.BulkPackets
open QuarticLattice MassiveGreen Finset Filter Topology BulkState
open BulkDistribution BulkTransport BulkSymmetry ForwardShift PositiveTime
open ScalarTransfer TransferSupport PlaneReflection
open SmearFourth (Weak)
open scoped Fin.CommRing InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t) {s : ℝ}

def Slab (f : Test) : Prop :=
  ∃ C : ℕ, ∀ z : Plane, f z ≠ 0 → 0 ≤ z.1 ∧ z.1 ≤ C

theorem short {f : Test} (h : Slab f) : Short (fun n => (part f : Site n → ℝ)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C,Eventually.of_forall fun n i p => ?_⟩
  have k : f (point i) ≠ 0 := by
    intro e
    exact p (by simp [part,coeff,e])
  obtain ⟨a,b⟩ := hc _ k
  change 0 ≤ coord i.1 at a
  change coord i.1 ≤ _ at b
  unfold coord at a b
  split at a
  next q =>
    rw [if_pos q,spacing,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
    exact_mod_cast b
  next q =>
    have d := Nat.sub_pos_of_lt i.1.isLt
    exact False.elim (a.not_gt (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (spacing_pos n)))

theorem forward {f : Test} (h : Slab f) : Future ht (BulkState.field ht (samplePart f)) := by
  let w : Word := ⟨_,_,samplePart f,short h,1⟩
  have e : atom ht w = BulkState.field ht (samplePart f) := by
    change center ht (BulkState.field ht (samplePart f)^1) = _
    rw [pow_one,center,BulkState.centered,zero_smul,sub_zero]
  rw [← e]
  exact Future.atom w

def word {f : Test} (h : Slab f) : words ht := by
  have u : Slab (-f) := by
    obtain ⟨C,k⟩ := h
    exact ⟨C,fun z e => k z (by simpa using e)⟩
  refine ⟨Φ ht f,?_⟩
  change Future ht (BulkState.field ht (samplePart f)-BulkState.field ht (samplePart (-f)))
  simpa only [neg_one_smul,sub_eq_add_neg] using
    Future.add (forward ht h) ((forward ht u).scale (-1))

def clock (s : ℝ) := rounded (s/2)+rounded (s/2)
def displace (s : ℝ) (n : ℕ) : Site n := ((clock s n : Axis n),0)

theorem accurate (hs : 0 < s) :
    Tendsto (fun n => point (displace s n)) QuarticTori.sizes (𝓝 (s,0)) := by
  have q : Tendsto (PhysicalTime.delay (clock s)) QuarticTori.sizes (𝓝 s) := by
    have a := (PhysicalTime.accurate hs).add (PhysicalTime.accurate hs)
    rw [add_halves] at a
    exact a
  apply (q.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))).congr'
  filter_upwards [q.abs.eventually (gt_mem_nhds (lt_add_one |s|)),
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(|s|+1)))).filter_mono
      QuarticTori.large] with n hn a
  have b : 2*|PhysicalTime.delay (clock s) n| < (n:ℝ)+1 := by linarith only [hn,a]
  have e := BulkTransport.interior (n := n) (clock s n:ℤ) (by rw [Int.cast_natCast]; exact b)
  rw [Int.cast_natCast] at e
  change (_,_) = (coord (clock s n:Axis n),coord (0:Axis n))
  rw [location,e,Int.cast_natCast]
  simp only [coord,Fin.val_zero,zero_le,if_true,Nat.cast_zero,zero_mul]
  rfl

theorem moved (hs : 0 < s) (f : Test) :
    Agree ht (T ht (clock s) (Φ ht f)) (Φ ht (translate (s,0) f)) :=
  shifted ht (accurate hs) f

variable {ht} (A : Model ht)
theorem correlation {f g : Test} (a : Slab f) (b : Slab g) (hs : 0 < s) :
    ⟪A.j (word ht a), P A s (A.j (word ht b))⟫_ℝ =
    state ht (Φ ht (translate (s,0) g)*Φ ht (reflect f)) := by
  rw [P,dif_pos hs,transfer,A.action,A.gram]
  change pairing ht (Φ ht f) (T ht (clock s) (Φ ht g)) = _
  rw [PositiveTime.symm,pairing,moved ht hs,mul_comm,PlaneReflection.action ht,mul_comm]

/-- Lattice time translation tends to the identity on each smeared
field in the state norm, before the reflected quotient. -/
theorem near (ht : Weak t) (f : Test) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s < r →
      state ht ((T ht (clock s) (Φ ht f) - Φ ht f)^2) < ε := by
  let M := 16*size f + 16*size f
  have mn : 0 ≤ M := add_nonneg (mul_nonneg (by norm_num) (size_pos _))
    (mul_nonneg (by norm_num) (size_pos _))
  have c : Tendsto (fun δ : ℝ => M*(δ^2+δ*(M+324))) (𝓝[>] 0) (𝓝 0) := by
    have a : Continuous (fun δ : ℝ => M*(δ^2+δ*(M+324))) := by fun_prop
    simpa using (a.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨δ,d,hδ⟩ := (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ M*(δ^2+δ*(M+324)) < ε
    from (eventually_mem_nhdsWithin.and (c.eventually (gt_mem_nhds hε)))).exists
  have a := f.continuous.uniformContinuous_of_tendsto_cocompact f.tendsto_cocompact
  obtain ⟨r,hr,k⟩ := Metric.uniformContinuous_iff.mp a (δ^2/2) (by positivity)
  refine ⟨r,hr,fun u p q => lt_of_le_of_lt ?_ hδ⟩
  let g := tick (clock u)
  let b (n : ℕ) (i : Site n) := coeff f ((g.p n).symm i) - coeff f i
  have total (n : ℕ) : ∑ i, |b n i| ≤ M := by
    refine (sum_le_sum fun i _ => abs_sub (coeff f ((g.p n).symm i)) (coeff f i)).trans ?_
    rw [sum_add_distrib,Equiv.sum_comp (g.p n).symm (fun i => |coeff f i|)]
    exact add_le_add (BulkDistribution.mass f n) (BulkDistribution.mass f n)
  have e (n : ℕ) : (T ht (clock u) (Φ ht f) - Φ ht f).val n = PolynomialComparison.X (b n) := by
    funext x
    change (smear ht f).val n (g.turn x) - (smear ht f).val n x = _
    rw [BulkDistribution.read,BulkDistribution.read]
    unfold b PolynomialComparison.X
    simp only [sub_mul,sum_sub_distrib]
    rw [← Equiv.sum_comp (g.p n) (fun j => coeff f ((g.p n).symm j)*x j)]
    simp only [Equiv.symm_apply_apply]
    rfl
  apply le_of_tendsto (BulkState.tendsto ht _)
  filter_upwards [(BulkTransport.uniform (accurate p) f (δ^2/2)
    (by positivity)).filter_mono (SchwingerLimit.refines _)] with n z
  have cell (i : Site n) : |b n i| ≤ δ^2*spacing n^2 := by
    have v : |f (point ((g.p n).symm i))-BulkTransport.translate (u,0) f (point i)| ≤ δ^2/2 := by
      have w := z ((g.p n).symm i)
      rw [show (g.p n).symm i + displace u n = i from (g.p n).apply_symm_apply i] at w
      exact w
    have a : |BulkTransport.translate (u,0) f (point i)-f (point i)| < δ^2/2 := by
      rw [← Real.dist_eq]
      apply k (a := point i-(u,0))
      rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,Prod.norm_def,
        Real.norm_eq_abs,abs_of_pos p,norm_zero,max_eq_left p.le]
      exact q
    have l := (abs_sub_le _ (BulkTransport.translate (u,0) f (point i)) _).trans (add_le_add v a.le)
    rw [add_halves] at l
    unfold b coeff
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right l (sq_nonneg _)
  change SmearFourth.E t (fun x => ((T ht (clock u) (Φ ht f)-Φ ht f).val n x)^2) ≤ _
  rw [e,BulkTransport.second ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total n) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (BulkTransport.row ht (total n) d cell i)
    (abs_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have p' : 0 ≤ PositiveSmear.D t i j := by
    rw [← BulkCorrelations.pair ht]
    exact (BulkCorrelations.model n ht).first le_rfl i j
  simpa only [abs_mul,abs_of_nonneg p'] using le_abs_self (b n i * (b n j * PositiveSmear.D t i j))

theorem reflected_le (x : algebra ht) : pairing ht x x ≤ state ht (x^2) := by
  have u := BulkState.positive ht (x - Motion.act ht mirror x)
  rw [sub_sq,two_mul,add_mul,map_add,map_sub,map_add,← Motion.pow,Motion.state_eq] at u
  unfold pairing
  linarith only [u]

theorem regularity {f : Test} (h : Slab f) : A.j (word ht h) ∈ regular A := by
  change ContinuousAt (fun s => P A s (A.j (word ht h))) 0
  apply Metric.continuousAt_iff.mpr
  intro ε e
  obtain ⟨r,hr,k⟩ := near ht f (pow_pos e 2)
  refine ⟨r,hr,fun {s} hs => ?_⟩
  rw [initial A le_rfl]
  rcases le_or_gt s 0 with p|p
  · rw [initial A p,dist_self]; exact e
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos p] at hs
  rw [dist_eq_norm,P,dif_pos p,transfer,A.action,← map_sub]
  apply lt_of_pow_lt_pow_left₀ 2 e.le
  rw [← real_inner_self_eq_norm_sq,A.gram]
  exact (reflected_le (ht := ht) _).trans_lt (k s p hs)

def ket {f : Test} (h : Slab f) : ScalarHamiltonian.K A :=
  ComplexOrbit.pack 0 ⟨A.j (word ht h),regularity A h⟩ 0

theorem orthogonal {f : Test} (h : Slab f) :
    ⟪ScalarHamiltonian.vacuum A,ket A h⟫_ℂ = 0 := ComplexOrbit.vacuum _

theorem matrix {f g : Test} (a : Slab f) (b : Slab g) (s : ℝ) :
    ⟪ket A a,(ScalarHamiltonian.flow A).T s (ket A b)⟫_ℂ =
      (⟪A.j (word ht a),P A s (A.j (word ht b))⟫_ℝ : ℂ) := by
  let z : regular A := ⟨A.j (word ht a),regularity A a⟩
  let w : regular A := ⟨A.j (word ht b),regularity A b⟩
  change ComplexOrbit.form (ComplexOrbit.pack 0 z 0)
    (ComplexOrbit.pack 0 (ScalarHamiltonian.motion A s w) (ScalarHamiltonian.motion A s 0)) = _
  rw [map_zero]
  simp only [ComplexOrbit.form,ComplexOrbit.vac,ComplexOrbit.R,ComplexOrbit.J,
    ComplexOrbit.pack,map_zero,zero_mul,zero_add,inner_zero_left,inner_zero_right,
    add_zero,sub_zero,Complex.ofReal_zero]
  rfl

theorem norm {f : Test} (a : Slab f) :
    ‖ket A a‖^2 = state ht (Φ ht (reflect f)*Φ ht f) := by
  have h := matrix A a a 0
  rw [(ScalarHamiltonian.flow A).zero,initial A le_rfl,A.gram] at h
  change ⟪ket A a,ket A a⟫_ℂ = (pairing ht (Φ ht f) (Φ ht f) : ℂ) at h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),h,PlaneReflection.covariance]
  rfl

theorem match_time {f g : Test} (a : Slab f) (b : Slab g) (hs : 0 ≤ s) :
    ⟪ket A a,(ScalarHamiltonian.flow A).T s (ket A b)⟫_ℂ =
      (state ht (Φ ht (BulkTransport.translate (s,0) g)*Φ ht (reflect f)) : ℂ) := by
  rw [matrix]
  rcases hs.eq_or_lt with e|e
  · rw [← e,initial A le_rfl,A.gram]
    have k : BulkTransport.translate (0,0) g = g := by
      ext u
      exact congrArg g (sub_zero u)
    rw [k]
    change (pairing ht (Φ ht f) (Φ ht g) : ℂ) = _
    rw [PositiveTime.symm,PlaneReflection.covariance,mul_comm]
  rw [correlation A a b e]

/-- Analytic continuation of the reflected two-point distribution,
including coincidence at zero time and a quantitative spectral bound. -/
theorem continuation {f g : Test} (a : Slab f) (b : Slab g) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W HeatBoundary.lower ∧ Continuous W ∧
      (∀ s : ℝ, 0 ≤ s → W (-(s:ℂ)*Complex.I) =
        (state ht (Φ ht (BulkTransport.translate (s,0) g)*Φ ht (reflect f)) : ℂ)) ∧
      (∀ s : ℝ, 0 ≤ s → ‖W (-(s:ℂ)*Complex.I)‖ ≤
        ‖ket A a‖ * (Real.exp (-(1/16)*s) * ‖ket A b‖)) ∧
      ∀ r : ℝ, Tendsto (fun s : ℝ => W (r-s*Complex.I)) (𝓝[>] 0)
        (𝓝 ⟪ket A a,(ScalarHamiltonian.realTime A).U r (ket A b)⟫_ℂ) := by
  refine ⟨ScalarBoundary.W A (ket A a) (ket A b),ScalarBoundary.analytic A _ _,
    HeatBoundary.continuous _ _ _ _,fun s hs => ?_,fun s hs => ?_,ScalarBoundary.boundary A _ _⟩
  · rw [ScalarBoundary.W,HeatBoundary.imaginary,match_time A a b hs]
  rw [ScalarBoundary.W,HeatBoundary.imaginary]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (ScalarHamiltonian.decay A _ (orthogonal A b) s hs) (norm_nonneg _))

end
end FromAxioms.BulkPackets
