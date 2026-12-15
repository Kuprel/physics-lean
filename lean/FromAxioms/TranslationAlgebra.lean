import FromAxioms.StoneConverse
import FromAxioms.SpinFrame

/-!
# Commuting bounded coordinates of the four-momentum

For a strongly continuous representation of translations, every bounded
operator commuting with the group preserves the graph of each generator.
Consequently its Cayley transform and the translations themselves lie in
the same commutative C⋆-algebra, the bicommutant of the representation.
-/
namespace FromAxioms.TranslationAlgebra

open Stone SpinFrame Complex
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Parameter := StrongDual ℝ Four

/-- Parametrize translations by linear functionals on momentum, as in
`TranslationSpectrum.Data`. No measures or spectral restrictions are inputs. -/
structure Action (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : Parameter → E ≃ₗᵢ[ℂ] E
  zero : ∀ x, U 0 x = x
  add : ∀ L K x, U (L+K) x = U L (U K x)
  strong : ∀ x, Continuous fun L => U L x

variable (T : Action E)

/-- Choose the minus sign here so the Fourier convention +iL(p)
agrees with Stone's evolution exp(−itH). -/
def axis (L : Parameter) : Flow E where
  U t := T.U ((-t) • L)
  zero x := by rw [neg_zero, zero_smul, T.zero]
  add s t x := by rw [neg_add, add_smul, T.add]
  strong x := (T.strong x).comp (continuous_id.neg.smul continuous_const)

def unit (L : Parameter) := (T.U L).toContinuousLinearEquiv.toContinuousLinearMap

theorem unit_add (L K : Parameter) : unit T (L + K) = unit T L * unit T K :=
  ContinuousLinearMap.ext (T.add L K)

variable [CompleteSpace E]

theorem unit_star (L : Parameter) : star (unit T L) = unit T (-L) := by
  unfold unit
  rw [LinearIsometryEquiv.star_eq_symm]
  ext x
  change (T.U L).symm x = T.U (-L) x
  apply (T.U L).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← T.add, add_neg_cancel, T.zero]

theorem cayley_commutes (F : Flow E) (B : E →L[ℂ] E)
    (c : ∀ s x, B (F.U s x) = F.U s (B x)) :
    B * StoneCayley.op (self_adjoint F) = StoneCayley.op (self_adjoint F) * B := by
  ext v
  obtain ⟨x,rfl⟩ := StoneCayley.parametrize (self_adjoint F) v
  have h := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (at_zero F x)
  change HasDerivAt (fun t => B (F.U t x.val)) (B (-I • generator F x)) 0 at h
  simp only [c, map_smul] at h
  let y : (generator F).domain := ⟨B x.val,h.differentiableAt⟩
  have eq : B (generator F x) = generator F y :=
    smul_right_injective E (neg_ne_zero.mpr I_ne_zero) (h.unique (at_zero F y))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, StoneCayley.apply, map_sub, map_add,
    map_smul, eq]
  exact (StoneCayley.apply (self_adjoint F) y).symm

def commutant := StarSubalgebra.centralizer ℂ (Set.range (unit T))

def algebra := StarSubalgebra.centralizer ℂ (commutant T : Set (E →L[ℂ] E))

theorem in_commutant (L : Parameter) : unit T L ∈ commutant T := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  rintro _ ⟨K,rfl⟩
  rw [unit_star, ← unit_add, ← unit_add, ← unit_add, ← unit_add, add_comm K L, add_comm (-K) L]
  exact ⟨rfl,rfl⟩

theorem commute_unit {B : E →L[ℂ] E} (h : B ∈ commutant T) (L : Parameter) :
    B * unit T L = unit T L * B :=
  ((StarSubalgebra.mem_centralizer_iff ℂ).mp h _ ⟨L,rfl⟩).1.symm

theorem unit_mem (L : Parameter) : unit T L ∈ algebra T := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  exact fun B h => ⟨commute_unit T h L, commute_unit T (star_mem h) L⟩

theorem cayley_mem (L : Parameter) : StoneCayley.op (self_adjoint (axis T L)) ∈ algebra T := by
  have e (B : E →L[ℂ] E) (h : B ∈ commutant T) (t : ℝ) (x : E) :
      B ((axis T L).U t x) = (axis T L).U t (B x) :=
    DFunLike.congr_fun (commute_unit T h ((-t) • L)) x
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  exact fun B h => ⟨cayley_commutes _ B (e B h),
    cayley_commutes _ (star B) (e _ (star_mem h))⟩

theorem le_commutant : algebra T ≤ commutant T :=
  StarSubalgebra.centralizer_le _ _ _ (by rintro _ ⟨L,rfl⟩; exact in_commutant T L)

theorem closed : IsClosed (algebra T : Set (E →L[ℂ] E)) :=
  Set.isClosed_centralizer _

instance : CommCStarAlgebra (algebra T) where
  toCStarAlgebra := StarSubalgebra.cstarAlgebra _ (h_closed := closed T)
  mul_comm a b := Subtype.ext ((StarSubalgebra.mem_centralizer_iff ℂ).mp b.property
    a.val (le_commutant T a.property)).1

abbrev Spectrum := ↥(WeakDual.characterSpace ℂ (algebra T))

def transform := gelfandStarTransform (algebra T)

def calculus : C(Spectrum T, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E) :=
  (algebra T).subtype.comp (transform T).symm.toStarAlgHom

theorem evaluate (a : algebra T) : calculus T (transform T a) = a.val :=
  congrArg Subtype.val ((transform T).symm_apply_apply a)

theorem faithful : Function.Injective (calculus T) :=
  Subtype.val_injective.comp (transform T).symm.injective

def wave (L : Parameter) : C(Spectrum T, ℂ) := transform T ⟨unit T L,unit_mem T L⟩
def circle (L : Parameter) : C(Spectrum T, ℂ) :=
  transform T ⟨StoneCayley.op (self_adjoint (axis T L)),cayley_mem T L⟩

theorem wave_at (L : Parameter) : calculus T (wave T L) = unit T L := evaluate T _
theorem circle_at (L : Parameter) :
    calculus T (circle T L) = StoneCayley.op (self_adjoint (axis T L)) := evaluate T _

end
end FromAxioms.TranslationAlgebra
