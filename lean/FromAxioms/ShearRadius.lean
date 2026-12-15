import FromAxioms.PlaneCharacter
import FromAxioms.CircleWeight

/-!
# The circle of frequencies of a massless particle

Averaging the shifts over rotations gives a scalar operator. The
character computes the scalar. In a rotation eigenvector this average
already gives the original diagonal coefficient, so the coefficient
is fixed by one nonnegative radius.
-/

namespace FromAxioms.ShearRadius
open MeasureTheory Filter SpinLittle ContinuousSpin LightPlane LittleCyclic
open UnitarySchur RadialAverage CircleWeight
noncomputable section

def kernel (r : ℝ) (u : ℂ) (z : Circle) :=
  Complex.exp ((r * (u * (z:ℂ)).re : ℝ) * Complex.I)

def mean (r : ℝ) (u : ℂ) := ∫ z, kernel r u z ∂σ

theorem polar (w : ℂ) : ∃ z : Circle, w = (‖w‖:ℂ) * (z:ℂ) := by
  by_cases h : w = 0
  · exact ⟨1,by simp [h]⟩
  have nz : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨⟨w / (‖w‖:ℂ),mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self nz]
  · exact (mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr nz)).symm

theorem average_frequency (w u : ℂ) :
    (∫ z : Circle, Complex.exp (↑(u*(z:ℂ)*w).re * Complex.I) ∂σ) = mean ‖w‖ u := by
  obtain ⟨z,e⟩ := polar w
  unfold mean
  conv_rhs => rw [← integral_mul_left_eq_self _ z]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  have b : u * (t:ℂ) * w = (‖w‖:ℂ) * (u * (↑(z*t):ℂ)) := by
    rw [Circle.coe_mul]
    nth_rw 1 [e]
    ring
  dsimp only [kernel]
  rw [b,Complex.re_ofReal_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Unitary ↥Light H}

def average (V : Unitary ↥Light H) (u : ℂ) :=
  ∫ z : Circle, S V (u*(z:ℂ)) ∂σ

theorem int (c : Continuous (S V)) (u : ℂ) :
    Integrable (fun z : Circle => S V (u*(z:ℂ))) σ :=
  (c.comp (show Continuous (fun z : Circle => u * (z:ℂ)) by fun_prop)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem integrable (c : Continuous (S V)) (u : ℂ) (x : H) :
    Integrable (fun z : Circle => S V (u*(z:ℂ)) x) σ :=
  ((c.comp (show Continuous (fun z : Circle => u * (z:ℂ)) by fun_prop)).clm_apply (continuous_const (y := x))
    ).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem moved (A : Light) (u : ℂ) (x : H) :
    S V (u * (spin A:ℂ)) (V A x) = V A (S V u x) := by
  change (V (shear _) * V A) x = (V A * V (shear u)) x
  rw [← map_mul,← map_mul,LightPlane.conjugate]

variable [CompleteSpace H]

theorem central (c : Continuous (S V)) (u : ℂ) (A : Light) :
    Commute (average V u) (op V A) := by
  apply ContinuousLinearMap.ext
  intro x
  change average V u (V A x) = op V A (average V u x)
  rw [average,ContinuousLinearMap.integral_apply (int c u),
    ContinuousLinearMap.integral_apply (int c u),
    ← (op V A).integral_comp_comm (integrable c u x),← integral_mul_left_eq_self _ (spin A)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [Circle.coe_mul,mul_comm (spin A:ℂ),← mul_assoc,moved]
  rfl

omit [CompleteSpace H] in
theorem invariant {n : ℤ} {x : H} (e : Weight V n x) (u : ℂ) (z : Circle) :
    inner ℂ x (S V (u*(z:ℂ)) x) = inner ℂ x (S V u x) := by
  obtain ⟨A,rfl⟩ := spin_onto z
  let w := root A
  have t : spin (rotation w) = spin A := by
    have h : root (rotation w) = root A := Circle.ext (rot_d w)
    simp [spin,h]
  have b := (V (rotation w)).inner_map_map x (S V u x)
  rw [← moved,t,e w,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc,Complex.conj_mul',length] at b
  simpa using b

theorem coefficients [Nontrivial H] (strong : ∀ x, Continuous fun A => V A x) (cyc : Cyclic V) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ n x, Weight V n x → ∀ u,
      (σ.real Set.univ:ℂ) * inner ℂ x (S V u x) = mean r u * inner ℂ x x := by
  have c := ShearContinuity.norm_continuous strong cyc
  obtain ⟨φ,w,one,val⟩ := PlaneCharacter.select strong cyc
  refine ⟨‖w‖,norm_nonneg _,fun n x e u => ?_⟩
  obtain ⟨a,h⟩ := ComplexSchur.scalar cyc _ (central c u)
  have eq : mean ‖w‖ u = a := by
    rw [← average_frequency]
    have d := φ.integral_comp_comm (int c u)
    change _ = φ (average V u) at d
    simpa only [val,h,map_smul,one,smul_eq_mul,mul_one] using d
  have ip : inner ℂ x (average V u x) = mean ‖w‖ u * inner ℂ x x := by
    rw [h,eq,smul_apply,inner_smul_right]
    rfl
  rw [average,ContinuousLinearMap.integral_apply (int c u),
    ← integral_inner (integrable c u x)] at ip
  simpa only [invariant e,integral_const,Complex.real_smul] using ip

end
end FromAxioms.ShearRadius
