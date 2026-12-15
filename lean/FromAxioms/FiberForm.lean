import FromAxioms.OrbitValue
import FromAxioms.RegularSpace

/-!
# The scalar product at one momentum

The densities of four superpositions determine the local inner product.
Its integral over any measurable region equals the scalar product of the
two projected states. This characterization proves sesquilinearity
everywhere, including at the chosen reference momentum.
-/

namespace FromAxioms.FiberForm
open MeasureTheory Filter ComplexConjugate SpinFrame SpinPoincare Wigner FrameChange
open HaarOrbit SharpMass ShellDensity RegularPacket DensityControl OrbitValue
open MomentumProjection
open scoped ENNReal
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} {O : Orbit h}
  {k : Shell O.mass}

abbrev Weight := ∀ s : Set Four, MeasurableSet s → ℂ

def Represents (O : Orbit h) (k : Shell O.mass) (a : Weight) (u : Spinor → ℂ) : Prop :=
  Continuous u ∧ ∃ f : Four → ℂ, Measurable f ∧ Integrable f O.ρ ∧
    (u =ᵐ[haar] fun g => f (g • k).momentum) ∧ ∀ s hs, ∫ p in s, f p ∂O.ρ = a s hs

namespace Represents
variable {a b : Weight} {u v : Spinor → ℂ}
omit [CompleteSpace H]

theorem eq (L : Section k) (p : Represents O k a u) (q : Represents O k a v) : u = v := by
  obtain ⟨cu,f,mf,i,e,t⟩ := p
  obtain ⟨cv,g,mg,j,d,r⟩ := q
  have a := Integrable.ae_eq_of_forall_setIntegral_eq _ _ i j
    (fun s hs _ => (t s hs).trans (r s hs).symm)
  have b : (fun z : Spinor => f (z • k).momentum) =ᵐ[haar] (fun z => g (z • k).momentum) :=
    (pull O L (measurableSet_eq_fun mf mg)).mp a
  exact (Continuous.ae_eq_iff_eq haar cu cv).mp (e.trans (b.trans d.symm))

theorem add (p : Represents O k a u) (q : Represents O k b v) :
    Represents O k (fun s hs => a s hs + b s hs) (fun g => u g + v g) := by
  obtain ⟨cu,f,mf,i,e,t⟩ := p
  obtain ⟨cv,g,mg,j,d,r⟩ := q
  refine ⟨cu.add cv,fun p => f p + g p,mf.add mg,i.add j,e.add d,fun s hs => ?_⟩
  rw [integral_add i.integrableOn j.integrableOn,t s hs,r s hs]

theorem sub (p : Represents O k a u) (q : Represents O k b v) :
    Represents O k (fun s hs => a s hs - b s hs) (fun g => u g - v g) := by
  obtain ⟨cu,f,mf,i,e,t⟩ := p
  obtain ⟨cv,g,mg,j,d,r⟩ := q
  refine ⟨cu.sub cv,fun p => f p - g p,mf.sub mg,i.sub j,e.sub d,fun s hs => ?_⟩
  rw [integral_sub i.integrableOn j.integrableOn,t s hs,r s hs]

theorem mul (p : Represents O k a u) (z : ℂ) :
    Represents O k (fun s hs => a s hs * z) (fun g => u g * z) := by
  obtain ⟨cu,f,mf,i,e,t⟩ := p
  refine ⟨cu.mul continuous_const,fun p => f p * z,mf.mul measurable_const,i.mul_const _,
    e.mul (EventuallyEq.refl _ _),fun s hs => ?_⟩
  rw [integral_mul_const,t s hs]

theorem star (p : Represents O k a u) :
    Represents O k (fun s hs => conj (a s hs)) (fun g => conj (u g)) := by
  obtain ⟨cu,f,mf,i,e,t⟩ := p
  refine ⟨Complex.continuous_conj.comp cu,fun p => conj (f p),Complex.continuous_conj.measurable.comp mf,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp i,e.fun_comp _,fun s hs => ?_⟩
  rw [integral_conj,t s hs]

end Represents

variable (L : Section k)

def D (x : RegularSpace.space O) (g : Spinor) : ℂ := profile O L x.property g

def B (x y : RegularSpace.space O) (g : Spinor) : ℂ :=
  ((D L (x+y) g - D L (x-y) g) +
    (D L (x - (RCLike.I : ℂ) • y) g - D L (x + (RCLike.I : ℂ) • y) g) * RCLike.I) * (4:ℂ)⁻¹

def projected (x : RegularSpace.space O) (s : Set Four) (hs : MeasurableSet s) := P (data h) hs x.val

theorem diagonal (x : RegularSpace.space O) :
    Represents O k (fun s hs => (‖projected x s hs‖:ℂ)^2) (D L x) := by
  have m : Measurable (O.density x.val) := Measure.measurable_rnDeriv _ _
  have fin : ∫⁻ p, O.density x.val p ∂O.ρ ≠ ∞ := by
    rw [← Measure.restrict_univ (μ := O.ρ),← withDensity_apply _ MeasurableSet.univ, O.distribution]
    exact measure_ne_top _ _
  have i := integrable_toReal_of_lintegral_ne_top m.aemeasurable fin
  refine ⟨Complex.continuous_ofReal.comp (continuous_profile O L x.property),
    fun p => (value O x.val p : ℂ), (DensityControl.measurable O x.val).complex_ofReal,
    i.ofReal,?_,fun s hs => ?_⟩
  · filter_upwards [profile_ae O L x.property] with g e
    exact congrArg Complex.ofReal e
  · change (∫ p in s, (value O x.val p : ℂ) ∂O.ρ) = (‖P (data h) hs x.val‖:ℂ)^2
    rw [integral_complex_ofReal,← Complex.ofReal_pow,sq_norm,Measure.real_def]
    unfold value
    rw [integral_toReal m.aemeasurable (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)),
      ← withDensity_apply _ hs,O.distribution]

theorem local_inner (x y : RegularSpace.space O) :
    Represents O k (fun s hs => inner ℂ (projected x s hs) (projected y s hs)) (B L x y) := by
  have b := (((diagonal L (x+y)).sub (diagonal L (x-y))).add
    (((diagonal L (x - (RCLike.I : ℂ) • y)).sub
      (diagonal L (x + (RCLike.I : ℂ) • y))).mul RCLike.I)).mul (4:ℂ)⁻¹
  unfold B
  simp only [inner_eq_sum_norm_sq_div_four, projected,Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_smul_of_tower,map_add,map_sub,map_smul,div_eq_mul_inv] at b ⊢
  exact b

theorem same (x : RegularSpace.space O) : B L x x = D L x := by
  apply Represents.eq L (local_inner L x x)
  simp only [inner_self_eq_norm_sq_to_K]
  exact diagonal L x

theorem hermitian (x y : RegularSpace.space O) (g : Spinor) :
    conj (B L y x g) = B L x y g := by
  have b := (local_inner L y x).star
  simp only [inner_conj_symm] at b
  exact congrFun (Represents.eq L b (local_inner L x y)) g

theorem add (x y z : RegularSpace.space O) (g : Spinor) :
    B L (x+y) z g = B L x z g + B L y z g := by
  have b := local_inner L (x+y) z
  simp only [projected,Submodule.coe_add,map_add,inner_add_left] at b
  exact congrFun (Represents.eq L b ((local_inner L x z).add (local_inner L y z))) g

theorem scalar (x y : RegularSpace.space O) (z : ℂ) (g : Spinor) :
    B L (z • x) y g = conj z * B L x y g := by
  have b := local_inner L (z • x) y
  simp only [projected,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,mul_comm (conj z)] at b
  rw [mul_comm]
  exact congrFun (Represents.eq L b ((local_inner L x y).mul (conj z))) g

theorem positive (x : RegularSpace.space O) (g : Spinor) : 0 ≤ (B L x x g).re := by
  rw [same,D,Complex.ofReal_re]
  have a : ∀ᵐ A ∂haar, 0 ≤ profile O L x.property A := by
    filter_upwards [profile_ae O L x.property] with A e
    rw [e]
    exact ENNReal.toReal_nonneg
  exact closure_minimal (Set.Subset.refl _) (isClosed_le continuous_const
    (continuous_profile O L x.property)) (haar.dense_of_ae a g)

@[instance_reducible] def form : PreInnerProductSpace.Core ℂ (RegularSpace.space O) where
  inner x y := B L x y 1
  conj_inner_symm x y := hermitian L x y _
  re_inner_nonneg x := positive L x _
  add_left x y z := add L x y z _
  smul_left x y z := scalar L x y z _

theorem transported (x : RegularSpace.space O) (A g : Spinor) :
    D L (RegularSpace.act O A x) g = D L x (A⁻¹*g) := by
  have e : (fun z => profile O L (RegularSpace.act O A x).property z) =
      fun z => profile O L x.property (A⁻¹*z) := by
    apply (Continuous.ae_eq_iff_eq haar (continuous_profile O L _)
      ((continuous_profile O L _).comp (continuous_const.mul continuous_id))).mp
    have m := measurableSet_eq_fun (DensityControl.measurable O (R U A x.val))
      ((DensityControl.measurable O x.val).comp (move A⁻¹).continuous.measurable)
    filter_upwards [profile_ae O L (RegularSpace.act O A x).property, (pull O L m).mp
      (transformed O A x.val), (measurePreserving_mul_left haar A⁻¹).quasiMeasurePreserving.ae
      (profile_ae O L x.property)] with z left mid right
    change profile O L (RegularSpace.act O A x).property z = profile O L x.property (A⁻¹*z)
    rw [left,right,mul_smul]
    exact mid
  exact congrArg Complex.ofReal (congrFun e g)

theorem invariant (x : RegularSpace.space O) (a : Little k) :
    B L (RegularSpace.act O a.val x) (RegularSpace.act O a.val x) 1 = B L x x 1 := by
  rw [same,same,transported]
  exact congrArg Complex.ofReal (independent O L x.property _ _ (by
    rw [mul_one,one_smul]
    exact inv_smul_eq_iff.mpr (MulAction.mem_stabilizer_iff.mp a.property).symm))

theorem integral (x : RegularSpace.space O) :
    ∫ p, value O x.val p ∂O.ρ = ‖x.val‖^2 := by
  unfold value
  have m : Measurable (O.density x.val) := Measure.measurable_rnDeriv _ _
  rw [integral_toReal m.aemeasurable (Measure.rnDeriv_lt_top _ _),
    ← Measure.restrict_univ (μ := O.ρ),← withDensity_apply _ MeasurableSet.univ,
    O.distribution]
  exact (data h).mass _

theorem nonzero : ∃ y : RegularSpace.space O, B L y y 1 ≠ 0 := by
  obtain ⟨x,hx,n⟩ := exists_packet O
  let w : RegularSpace.space O := ⟨x,hx⟩
  by_contra! eq
  have a : ∀ᵐ g ∂haar, value O x (g • k).momentum = 0 := by
    filter_upwards [profile_ae O L hx] with g e
    have z := eq (RegularSpace.act O g⁻¹ w)
    rw [same,transported,inv_inv,mul_one,D] at z
    exact e.symm.trans (Complex.ofReal_eq_zero.mp z)
  have zero := (pull O L (measurableSet_eq_fun (DensityControl.measurable O x)
    (measurable_const (a := (0:ℝ))))).mpr a
  have u := integral w
  change (∫ p, value O x p ∂O.ρ) = ‖x‖^2 at u
  rw [integral_congr_ae zero] at u
  exact n (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using u.symm)))
end
end FromAxioms.FiberForm
