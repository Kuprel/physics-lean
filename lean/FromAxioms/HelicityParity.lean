import FromAxioms.HelicityReflection

/-! # Full parity on the connected Poincaré double cover -/

namespace FromAxioms.HelicityReflection
noncomputable section
open SpinFrame SpinPoincare SpinOrbit Wigner Matrix SpinWave MeasureTheory
open scoped ComplexConjugate
open ParticleHilbert Filter
open scoped ENNReal

def turn : Lifted := ⟨0,SpinOrbit.flip⟩

def spatialParity (x : Four) : Four := ![x 0,-x 1,-x 2,-x 3]

theorem coordinates (x : Four) : event turn (reflect x) = spatialParity x := by
  change 0 + matrix SpinOrbit.flip *ᵥ reflect x = _
  rw [zero_add]
  apply SpinFrame.injective
  rw [SpinFrame.covariance,reflect_coords]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pack,spatialParity,SpinOrbit.flip,mat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def parity : Lifted →* Lifted := (MulAut.conj turn).toMonoidHom.comp reflectMotion

theorem commute_turn (g : Lifted) : parity g * turn = turn * reflectMotion g := by
  change turn * reflectMotion g * turn⁻¹ * turn = _
  rw [inv_mul_cancel_right]

theorem event_parity (g : Lifted) (x : Four) :
    event (parity g) (spatialParity x) = spatialParity (event g x) := by
  rw [← coordinates,← event_mul,commute_turn,event_mul,← coordinates]
  apply congrArg (event turn)
  change reflect g.shift + matrix (bar g.linear) *ᵥ reflect x =
    reflect (g.shift + matrix g.linear *ᵥ x)
  rw [← covariance,reflect,reflect,reflect,mulVec_add]

theorem central_turn (g : Lifted) : turn * turn * g = g * (turn * turn) := by
  have hs : SpinOrbit.flip * SpinOrbit.flip = -1 := by
    apply mat_injective
    rw [mat_mul,mat_neg,mat_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpinOrbit.flip,mat,Matrix.mul_apply,Fin.sum_univ_two]
  have ht : turn * turn = (⟨0,-1⟩ : Lifted) := by
    refine Motion.ext ?_ hs
    change 0 + matrix SpinOrbit.flip *ᵥ 0 = 0
    rw [mulVec_zero,zero_add]
  rw [ht]
  apply Motion.ext
  · change 0 + matrix (-1) *ᵥ g.shift = g.shift + matrix g.linear *ᵥ 0
    rw [matrix_neg,matrix_one,one_mulVec,mulVec_zero,zero_add,add_zero]
  · change -1 * g.linear = g.linear * -1
    apply mat_injective
    rw [mat_mul,mat_mul,mat_neg,mat_one,Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one]

theorem parity_twice (g : Lifted) : parity (parity g) = g := by
  have he : reflectMotion (reflectMotion g) = g :=
    Motion.ext (reflect_twice _) (bar_bar _)
  have ht : reflectMotion turn = turn :=
    Motion.ext (show reflect 0 = 0 by rw [reflect,mulVec_zero]) bar_flip
  apply mul_right_cancel (b := turn * turn)
  rw [← mul_assoc,commute_turn,mul_assoc,← ht,← map_mul,ht,commute_turn,
    map_mul,ht,he,← mul_assoc,central_turn]

/-- The half turn converts the y reflection into spatial inversion. -/
def transfer (n : ℤ) : LightSpace ≃ₗᵢ[ℂ] LightSpace :=
  unitaryMirror.trans (light (-n) turn)

theorem parity_action (n : ℤ) (g : Lifted) (f : LightSpace) :
    transfer n (light n g f) = light (-n) (parity g) (transfer n f) := by
  rw [transfer,LinearIsometryEquiv.trans_apply,intertwine,LinearIsometryEquiv.trans_apply]
  simpa only [map_mul] using! congrArg (fun h => (light (-n) h) (unitaryMirror f)) (commute_turn g).symm


/-- The reflected connected representation has exactly the opposite
label. In particular a single nonzero label cannot implement parity. -/
theorem partner_iff (n m : ℤ) :
    (∃ T : LightSpace ≃ₗᵢ[ℂ] LightSpace, ∀ g f,
      T (light n g f) = light m (parity g) (T f)) ↔ m = -n := by
  constructor
  · rintro ⟨T,h⟩
    symm
    apply (SpinLabels.light_iff (-n) m).mp
    refine ⟨(transfer n).symm.trans T,fun g f => ?_⟩
    obtain ⟨a,rfl⟩ := (transfer n).surjective f
    have he := parity_action n (parity g) a
    rw [parity_twice] at he
    rw [← he,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,h,parity_twice]
  · rintro rfl
    exact ⟨transfer n,parity_action n⟩

theorem single_sector (n : ℤ) (hn : n ≠ 0) :
    ¬ ∃ T : LightSpace ≃ₗᵢ[ℂ] LightSpace, ∀ g f,
      T (light n g f) = light n (parity g) (T f) := by
  rw [partner_iff]
  omega

/-- If a larger representation contains helicity n/2 and admits
parity, it also contains a copy of helicity -n/2. -/
theorem contains_partner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Lifted →* (H ≃ₗᵢ[ℂ] H)) (P : H ≃ₗᵢ[ℂ] H)
    (hP : ∀ g x, P (U g x) = U (parity g) (P x)) (n : ℤ)
    (E : LightSpace →ₗᵢ[ℂ] H) (he : ∀ g f, E (light n g f) = U g (E f)) :
    ∃ D : LightSpace →ₗᵢ[ℂ] H, ∀ g f, D (light (-n) g f) = U g (D f) := by
  refine ⟨P.toLinearIsometry.comp (E.comp (transfer n).symm.toLinearIsometry),fun g f => ?_⟩
  obtain ⟨a,rfl⟩ := (transfer n).surjective f
  have h := parity_action n (parity g) a
  rw [parity_twice] at h
  change P (E ((transfer n).symm _)) = U g (P (E ((transfer n).symm _)))
  rw [← h,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    he,hP,parity_twice]


end
end FromAxioms.HelicityReflection
