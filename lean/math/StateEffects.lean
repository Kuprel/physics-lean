import math.UnitaryActions
import math.ManyBitPauli

/-!
# Which affine odds can be measured?

On trace-one inputs the constant term of an affine reading can be
absorbed in its linear part. The trace pairing identifies this linear
part on the Hermitian space. Conversely an effect is measured by a
change of basis, a basis measurement and classical randomization.
-/
namespace Theory.StateEffects
open Matrix StateAutomorphisms KadisonWigner UnitaryActions Universal
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℂ

abbrev Herm (ι : Type*) [Fintype ι] := selfAdjoint.submodule ℝ (Matrix ι ι ℂ)

def pairing (ι : Type*) [Fintype ι] :
    Herm ι →ₗ[ℝ] Module.Dual ℝ (Herm ι) :=
  LinearMap.mk₂ ℝ (fun A B : Herm ι => (A.val * B.val).trace.re)
    (by intros; simp [Matrix.add_mul])
    (by intros; simp [Matrix.smul_mul, Complex.real_smul])
    (by intros; simp [Matrix.mul_add])
    (by intros; simp [Matrix.mul_smul, Complex.real_smul])

theorem pairing_onto (ι : Type*) [Fintype ι] : Function.Surjective (pairing ι) := by
  have hd : Module.finrank ℝ (Herm ι) = Module.finrank ℝ (Module.Dual ℝ (Herm ι)) := Subspace.dual_finrank_eq.symm
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := pairing ι) hd).mp ?_
  apply (injective_iff_map_eq_zero _).mpr
  intro A h
  have ha : A.val.IsHermitian := A.property
  have he : (A.val * A.val).trace.re = 0 := DFunLike.congr_fun h A
  apply Subtype.ext
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [ha.eq, ← ManyBitPauli.trace_real ha ha, he, Complex.ofReal_zero]

def odds (E : M) : M →ₗ[ℝ] ℝ where
  toFun A := (E * A).trace.re
  map_add' := by intros; simp [Matrix.mul_add]
  map_smul' := by intros; simp [Matrix.mul_smul, Complex.real_smul]

theorem affine_trace (f : M →ᵃ[ℝ] ℝ) :
    ∃ E : M, E.IsHermitian ∧ Set.EqOn f (odds E) (densities ι) := by
  let L : M →ₗ[ℝ] ℝ := {
    toFun := fun A => f.linear A + A.trace.re * f 0
    map_add' := by intros; rw [map_add, trace_add, Complex.add_re, add_mul]; abel
    map_smul' := by
      intros
      simp only [map_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
        RingHom.id_apply, smul_eq_mul, mul_add, mul_assoc] }
  obtain ⟨E,he⟩ := pairing_onto ι (L.comp (Herm ι).subtype)
  refine ⟨E.val,E.property,fun A ha => ?_⟩
  have h : odds E.val A = f.linear A + A.trace.re * f 0 :=
    DFunLike.congr_fun he (⟨A,ha.1.isHermitian⟩ : Herm ι)
  rw [h, ha.2, Complex.one_re, one_mul]
  simpa only [vadd_eq_add, add_zero] using (f.map_vadd 0 A)

variable [DecidableEq ι]

def Effect (E : M) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

theorem valid {E A : M} (he : Effect E) (ha : A ∈ densities ι) :
    odds E A ∈ Set.Icc (0 : ℝ) 1 := by
  have h := Capacity.born_probability_valid A E ha.1 ha.2 he.1 he.2
  change (E * A).trace.re ∈ _
  rw [trace_mul_comm]
  exact ⟨h.1,h.2.1⟩

theorem affine_effect (f : M →ᵃ[ℝ] ℝ)
    (hf : Set.MapsTo f (densities ι) (Set.Icc (0 : ℝ) 1)) :
    ∃ E : M, Effect E ∧ Set.EqOn f (odds E) (densities ι) := by
  obtain ⟨E,he,eq⟩ := affine_trace f
  have h (A : M) (ha : A ∈ densities ι) : (E * A).trace.re ∈ Set.Icc (0 : ℝ) 1 :=
    by change odds E A ∈ _; rw [← eq ha]; exact hf ha
  refine ⟨E,⟨positive_of_pure he (fun v hv => (h _ (ketbra_mem hv)).1),
    positive_of_pure (PosSemidef.one.isHermitian.sub he) ?_⟩,eq⟩
  intro v hv
  have ha := ketbra_mem hv
  rw [sub_mul, one_mul, trace_sub, ha.2, Complex.sub_re, Complex.one_re]
  exact sub_nonneg.mpr (h _ ha).2

def process (p : ι → ℝ) (A : M) : ℝ := ∑ i, p i * odds (basisP i) A

theorem effect_spectral {E : M} (he : Effect E) :
    ∃ (U : M) (p : ι → ℝ), Uᴴ * U = 1 ∧ (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ A, odds E A = process p (conjN U A) := by
  obtain ⟨v,p,hv,hh⟩ := spectral he.1.isHermitian
  let V : M := Matrix.of fun i j => v j i
  have hu : Vᴴ * V = 1 := by
    ext i j
    simpa [V, Matrix.mul_apply, Matrix.one_apply, dotProduct] using hv i j
  refine ⟨Vᴴ,p,adj_unitary hu,fun i => ?_, fun A => ?_⟩
  · have hi := ketbra_mem (show star (v i) ⬝ᵥ v i = 1 by rw [hv, ite_eq_left rfl])
    have h := valid he hi
    change (E * ketbra (v i) (v i)).trace.re ∈ _ at h
    simpa only [hh, spectral_mul v p hv i, trace_smul, hi.2, Complex.real_smul,
      mul_one, Complex.ofReal_re] using h
  · change (E * A).trace.re = _
    rw [hh, Finset.sum_mul, trace_sum, Complex.re_sum, process]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk : ketbra (v i) (v i) = conjN V (basisP i) := by
      rw [basisP, conjN_ketbra, mulVec_single_one]
      rfl
    rw [Matrix.smul_mul,trace_smul, Complex.real_smul, Complex.re_ofReal_mul, hk,
      ← conj_trace (adj_unitary hu), conj_mul (adj_unitary hu), ← conjN_mul Vᴴ, hu, conjN_one]
    rfl

/-- A theory can measure the basis after a reversible change and report
yes with a chosen probability for each outcome. -/
def EffectProcessing (G : Set (M → M)) (E : Set (M → ℝ)) : Prop :=
  ∀ f ∈ G, ∀ p : ι → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
    ∃ g ∈ E, Set.EqOn g (process p ∘ f) (densities ι)

def ExactEffects (E : Set (M → ℝ)) : Prop :=
  (∀ g ∈ E, ∃ A, Effect A ∧ Set.EqOn g (odds A) (densities ι)) ∧
    ∀ A : M, Effect A → ∃ g ∈ E, Set.EqOn g (odds A) (densities ι)

theorem manyBits_effects {G : Set (M → M)} {E : Set (M → ℝ)}
    (hg : ∀ U : M, Uᴴ * U = 1 → ∃ f ∈ G, Set.EqOn f (conjN U) (densities ι))
    (ha : ∀ g ∈ E, ∃ a : M →ᵃ[ℝ] ℝ, Set.EqOn g a (densities ι))
    (hv : ∀ g ∈ E, Set.MapsTo g (densities ι) (Set.Icc (0 : ℝ) 1))
    (hp : EffectProcessing G E) : ExactEffects E := by
  constructor
  · intro g h
    obtain ⟨a,he⟩ := ha g h
    obtain ⟨A,hA,he'⟩ := affine_effect a (by intro X hx; rw [← he hx]; exact hv g h hx)
    exact ⟨A,hA,he.trans he'⟩
  · intro A h
    obtain ⟨U,p,hu,hp',he⟩ := effect_spectral h
    obtain ⟨f,hf,hf'⟩ := hg U hu
    obtain ⟨g,hg',he'⟩ := hp f hf p hp'
    exact ⟨g,hg',fun X hx => by rw [he' hx, Function.comp_apply, hf' hx, he]⟩

end
end Theory.StateEffects
