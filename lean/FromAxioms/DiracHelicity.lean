import FromAxioms.DiracLeg

/-!
# Physical helicity-two radiation on Dirac lines

For a complex helicity square, impose the vacuum equation on its real
and imaginary parts. The Einstein trace forces (q · e)² = 0. The remaining
field equation then forces e · e = 0. No transverse or traceless gauge
condition is supplied to the scattering theorem.
-/
namespace FromAxioms.SoftShell.Dirac
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology
open RadiativeModes (Tensor Physical Vacuum)

def part (e : V) (f : ℂ →ₗ[ℝ] ℝ) : Tensor := fun i j => f (e i * e j)

theorem pair_eq (q : Four) (e : V) :
    ∑ i, (sgn i * q i) • e i = mink (vec q) e := by
  simp [Fin.sum_univ_four, sgn, Complex.real_smul, vec, mink]

theorem once (q : Four) (e : V) (f : ℂ →ₗ[ℝ] ℝ) (i : Fin 4) :
    contract q (part e f) i = f (mink (vec q) e * e i) := by
  rw [← pair_eq, Finset.sum_mul, map_sum]
  simp only [contract, part, smul_mul_assoc, map_smul, smul_eq_mul]

theorem twice (q : Four) (e : V) (f : ℂ →ₗ[ℝ] ℝ) :
    contract2 q (part e f) = f (mink (vec q) e ^ 2) := by
  have he : contract2 q (part e f) = ∑ i, sgn i * q i * contract q (part e f) i := by
    simp only [contract2, contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [part, part, mul_comm (e i) (e j)]
    ring
  rw [he, pow_two]
  conv_rhs => rhs; rhs; rw [← pair_eq]
  simp only [once, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]

theorem trace_eq (e : V) (f : ℂ →ₗ[ℝ] ℝ) : tr (part e f) = f (mink e e) := by
  simp [part, tr, Fin.sum_univ_four, mink, sgn]

variable {q : Four} {e : V}

theorem trace_constraint (hq : ksq q = 0) (f : ℂ →ₗ[ℝ] ℝ)
    (h : Vacuum q (part e f)) : f (mink (vec q) e ^ 2) = 0 := by
  have ht := Reciprocity.tr_einstein q (part e f)
  rw [show candidate 1 (-1) 1 (-1) 1 q (part e f) = 0 from h, twice, hq,
    show tr 0 = 0 by simp [tr]] at ht
  linarith

theorem tensor_constraint (hn : q ≠ 0) (hq : ksq q = 0) (he : mink (vec q) e = 0)
    (f : ℂ →ₗ[ℝ] ℝ) (h : Vacuum q (part e f)) : f (mink e e) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hs := congrFun (congrFun h i) i
  simp only [candidate, once, twice, he, trace_eq, hq, Pi.zero_apply,
    zero_mul, mul_zero, zero_add, add_zero, map_zero, zero_pow (by decide : 2 ≠ 0),
    one_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero hi hi)

/-- At least one quadrature represents a nonzero physical wave. -/
structure Wave (q : Four) (e : V) : Prop where
  nonzero : q ≠ 0
  realPart : Vacuum q (part e Complex.reLm)
  imagPart : Vacuum q (part e Complex.imLm)
  physical : Physical q (part e Complex.reLm) ∨ Physical q (part e Complex.imLm)

theorem Wave.constraints (w : Wave q e) :
    minkowski q q = 0 ∧ mink (vec q) e = 0 ∧ mink e e = 0 := by
  have hq : ksq q = 0 := w.physical.elim (RadiativeModes.null w.realPart)
    (RadiativeModes.null w.imagPart)
  have he : mink (vec q) e = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    exact Complex.ext (trace_constraint hq _ w.realPart) (trace_constraint hq _ w.imagPart)
  exact ⟨(RadiativeModes.square q).symm.trans hq, he,
    Complex.ext (tensor_constraint w.nonzero hq he _ w.realPart)
      (tensor_constraint w.nonzero hq he _ w.imagPart)⟩

theorem Data.graviton {ι : Type*} [Fintype ι] (d : Data ι) (B : Hard d.u) (w : Wave d.q e) :
    mink (vec d.q) e = 0 ∧ mink e e = 0 ∧
    d.Forced B (d.stress e) (soft 2 d.weights (vec ∘ d.p) (vec d.q) e * B.H d.u) := by
  obtain ⟨hq, he, htr⟩ := w.constraints
  exact ⟨he, htr, d.metric B e hq he⟩

/-- The standard helicity used in the scattering argument is physical. -/
theorem standard : Wave Gauge.q pol := by
  have hs : ksq Gauge.q = 0 := by norm_num [ksq_eq, Gauge.q, Forces.vec4_2, Forces.vec4_3]
  have hq : mink (vec Gauge.q) pol = 0 := by
    norm_num [mink, Emission.vec, Gauge.q, pol, Forces.vec4_2, Forces.vec4_3]
  have ht : mink pol pol = 0 := by norm_num [mink, pol, Forces.vec4_2, Forces.vec4_3, Complex.I_mul_I]
  have hw (f : ℂ →ₗ[ℝ] ℝ) : Vacuum Gauge.q (part pol f) := by
    funext i j
    simp [candidate, hs, trace_eq, once, twice, hq, ht]
  refine ⟨?_, hw _, hw _, Or.inl ?_⟩
  · intro he
    simpa [Gauge.q] using congrFun he 0
  · rintro ⟨ξ, hξ⟩
    have h := congrFun (congrFun hξ 1) 1
    simp [Gauge.q, pureGauge, part, pol] at h

end
end FromAxioms.SoftShell.Dirac
