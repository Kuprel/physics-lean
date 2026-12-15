import FromAxioms.MetricVertex
import FromAxioms.Reciprocity

/-!
# Physical polarizations of the two free symbols

At nonzero wave vector, discard pure gauges. The Maxwell equation then
forces a null wave vector and transverse polarization. For the linearized
Einstein symbol we construct a transverse traceless representative of
each nonzero gauge class. Insert that representative into the scalar
metric variation to obtain the outgoing graviton factor.
-/
namespace FromAxioms.RadiativeModes
noncomputable section
open Forces QEDScattering Matrix
abbrev Tensor := Fin 4 → Fin 4 → ℝ

theorem dot_eq (q a : Four) : kdot q a = minkowski q a := by
  simp [kdot, sgn, minkowski_apply, Fin.sum_univ_four]

theorem square (q : Four) : ksq q = minkowski q q := dot_eq q q

theorem photon (q a : Four) (hq : q ≠ 0) (h : candidate1 1 (-1) q a = 0)
    (hn : ¬ ∃ t : ℝ, a = t • q) : PremiseLinks.MasslessTransverse minkowski q a := by
  apply TreeResponse.photon _ q a _ hn hq
  funext i
  have he := congrFun h i
  simp only [candidate1, one_mul, neg_one_mul, square, dot_eq, Pi.zero_apply] at he
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

def Vacuum (q : Four) (h : Tensor) := candidate 1 (-1) 1 (-1) 1 q h = 0
def Physical (q : Four) (h : Tensor) := ¬ ∃ ξ, h = pureGauge q ξ
def reduced (q : Four) (h : Tensor) : Four := fun i => contract q h i - q i * tr h / 2

variable {q : Four} {h : Tensor}

/-- In vacuum the symbol is a pure gauge times the reciprocal of q²
unless q² vanishes. This argument works before gauge fixing. -/
theorem trace_reversed (hv : Vacuum q h) (i j : Fin 4) :
    ksq q * h i j = pureGauge q (reduced q h) i j := by
  have ht := Reciprocity.tr_einstein q h
  rw [show candidate 1 (-1) 1 (-1) 1 q h = 0 from hv, show tr 0 = 0 by simp [tr]] at ht
  have he := congrFun (congrFun hv i) j
  simp only [candidate, Pi.zero_apply] at he
  unfold pureGauge reduced
  linear_combination he + eta i j / 2 * ht

theorem null (hv : Vacuum q h) (hn : Physical q h) : ksq q = 0 := by
  by_contra hh
  refine hn ⟨(ksq q)⁻¹ • reduced q h, ?_⟩
  funext i j
  rw [← mul_right_inj' hh, trace_reversed hv]
  simp only [pureGauge, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem harmonic (hq : q ≠ 0) (hv : Vacuum q h) (hn : Physical q h) : reduced q h = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  change q i ≠ 0 at hi
  have he (j : Fin 4) : q i * reduced q h j + q j * reduced q h i = 0 := by
    have hw := trace_reversed hv i j
    rw [null hv hn, zero_mul] at hw
    exact hw.symm
  have hz : reduced q h i = 0 :=
    (mul_eq_zero.mp (show q i * reduced q h i = 0 by linarith [he i])).resolve_left hi
  funext j
  have hj := he j
  rw [hz, mul_zero, add_zero] at hj
  exact (mul_eq_zero.mp hj).resolve_left hi

theorem gauge_vector (hq : q ≠ 0) (u : ℝ) : ∃ ξ, kdot q ξ = u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  have hn : sgn i * q i ≠ 0 := mul_ne_zero (by fin_cases i <;> simp [sgn]) hi
  refine ⟨Pi.single i (u / (sgn i * q i)), ?_⟩
  rw [kdot, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_div_cancel₀ _ hn]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · simp

theorem representative (hq : q ≠ 0) (hs : ∀ i j, h i j = h j i)
    (hv : Vacuum q h) (hn : Physical q h) :
    ∃ ξ, let H := h - pureGauge q ξ
         H ≠ 0 ∧ (∀ i j, H i j = H j i) ∧ tr H = 0 ∧ contract q H = 0 := by
  obtain ⟨ξ,hξ⟩ := gauge_vector hq (tr h / 2)
  refine ⟨ξ, sub_ne_zero.mpr (fun he => hn ⟨ξ,he⟩), ?_, ?_, ?_⟩
  · intro i j
    simp only [Pi.sub_apply, pureGauge, hs i j]
    ring
  · have he : tr (h - pureGauge q ξ) = tr h - 2 * kdot q ξ := by
      simp only [tr, kdot, Pi.sub_apply, pureGauge, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he, hξ]
    ring
  · funext i
    have he : contract q (h - pureGauge q ξ) i =
        contract q h i - ksq q * ξ i - q i * kdot q ξ := by
      simp only [contract, ksq, kdot, Pi.sub_apply, pureGauge, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he, hξ, null hv hn]
    have hz := congrFun (harmonic hq hv hn) i
    simp only [reduced, Pi.zero_apply] at hz
    change _ = (0 : ℝ)
    linarith


/-- Raise both indices so that the arguments of the form are the
covariant momenta used by the wave symbols. -/
def polarization (H : Tensor) : MetricVertex.Polarization :=
  Matrix.toBilin' (Matrix.of fun i j => sgn i * sgn j * H i j)

theorem component (H : Tensor) (i j : Fin 4) :
    polarization H (Pi.single i 1) (Pi.single j 1) = sgn i * sgn j * H i j := by
  simp [polarization, Matrix.toBilin'_apply', mulVec, dotProduct, Pi.single_apply]

theorem transverse (H : Tensor) (hc : contract q H = 0) (v : Four) :
    polarization H q v = 0 := by
  have he : polarization H q v = ∑ j, sgn j * v j * contract q H j := by
    simp only [polarization, Matrix.toBilin'_apply', mulVec, dotProduct,
      Matrix.of_apply, Finset.mul_sum, contract]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp [he, hc]

theorem traceless (H : Tensor) : Soft.metricTrace (polarization H) = tr H := by
  unfold Soft.metricTrace tr
  apply Finset.sum_congr rfl
  intro i _
  rw [component]
  fin_cases i <;> simp [eta, sgn]

theorem symmetric (H : Tensor) (hs : ∀ i j, H i j = H j i) (x y : Four) :
    polarization H x y = polarization H y x := by
  simp only [polarization, Matrix.toBilin'_apply', mulVec, dotProduct,
    Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hs i j]
  ring

/-- The dispersion relation and TT conditions are conclusions. -/
theorem physical_polarization (hq : q ≠ 0) (hs : ∀ i j, h i j = h j i)
    (hv : Vacuum q h) (hn : Physical q h) :
    minkowski q q = 0 ∧ ∃ ξ, let ε := polarization (h - pureGauge q ξ)
      ε ≠ 0 ∧ (∀ a b, ε a b = ε b a) ∧ (∀ v, ε q v = 0) ∧ Soft.metricTrace ε = 0 := by
  obtain ⟨ξ,hn',hs',ht,hc⟩ := representative hq hs hv hn
  refine ⟨(square q).symm.trans (null hv hn), ξ, ?_, symmetric _ hs',
    transverse _ hc, (traceless _).trans ht⟩
  intro he
  apply hn'
  funext i j
  have hz := component (h - pureGauge q ξ) i j
  rw [he] at hz
  have nonzero (a : Fin 4) : sgn a ≠ 0 := by fin_cases a <;> simp [sgn]
  exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero (nonzero i) (nonzero j))

/-- From a radiative solution to its outgoing spin-two factor, using
the free scalar inverse and the derivative of the metric action. -/
theorem graviton (hq : q ≠ 0) (hs : ∀ i j, h i j = h j i)
    (hv : Vacuum q h) (hn : Physical q h) (p : Four) (g m : ℝ)
    (hp : minkowski p p = -m^2) (hoff : minkowski (p+q) (p+q) + m^2 ≠ 0)
    {x : ℝ} (hx : (minkowski (p+q) (p+q) + m^2) * x = 1) :
    ∃ ξ, let ε := polarization (h - pureGauge q ξ)
         ε ≠ 0 ∧ deriv (TreeResponse.inMetric minkowski ε (MetricVertex.density g ε) g m p (p+q)) 0 * x =
           g * (ε p p / minkowski p q) := by
  obtain ⟨hqq,ξ,he,hs',ht,htr⟩ := physical_polarization hq hs hv hn
  exact ⟨ξ,he,MetricVertex.emitted _ hs' htr g m p q hp hqq ht hoff hx⟩

theorem electromagnetic {a : Four} (hq : q ≠ 0) (h : candidate1 1 (-1) q a = 0)
    (hn : ¬ ∃ t : ℝ, a = t • q) (p : Four) (m e : ℝ)
    (hp : minkowski p p = -m^2) (hoff : minkowski (p+q) (p+q) + m^2 ≠ 0)
    {x : ℝ} (hx : (minkowski (p+q) (p+q) + m^2) * x = 1) :
    deriv (TreeResponse.coupled minkowski e m p (p+q) a) 0 * x =
      e * (minkowski p a / minkowski p q) := by
  rw [(TreeResponse.minimal_scalar _ minkowski_symm _ _ _ _ _).deriv,
    (TreeResponse.inverse_scalar _ _ _ hoff x).mp hx]
  exact PremiseLinks.soft_factor_from_vertex _ minkowski_symm p q a m e hp (photon q a hq h hn)

/-- Nontrivial gravitational wave, with both transverse axes visible. -/
theorem example_wave : ∃ (q : Four) (h : Tensor),
    q ≠ 0 ∧ (∀ i j, h i j = h j i) ∧ Vacuum q h ∧ Physical q h := by
  let q : Four := ![1,0,0,1]
  let h : Tensor := fun i j => if i = j then ![0,1,-1,0] i else 0
  refine ⟨q,h,?_,?_,?_,?_⟩
  · intro he
    simpa [q] using congrFun he 0
  · intro i j
    by_cases hij : i = j
    · rw [hij]
    · simp [h,hij,Ne.symm hij]
  · have hk : ksq q = 0 := by simp [ksq_eq,q]
    have ht : tr h = 0 := by norm_num [tr,h,Fin.sum_univ_four,sgn,vec4_2,vec4_3]
    have hc (i : Fin 4) : contract q h i = 0 := by
      fin_cases i <;> norm_num [contract,h,q,Fin.sum_univ_four,sgn,vec4_2,vec4_3]
    have hc' : contract2 q h = 0 := by
      norm_num [contract2,h,q,Fin.sum_univ_four,sgn,vec4_2,vec4_3]
    funext i j
    simp [candidate,hk,ht,hc,hc']
  · rintro ⟨ξ,hξ⟩
    have := congrFun (congrFun hξ 1) 1
    simp [h,pureGauge,q] at this

end
end FromAxioms.RadiativeModes
