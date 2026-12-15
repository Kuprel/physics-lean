import FromAxioms.QuantumTheory

/-!
# The finite quantum model with arbitrary outcome labels

Use the original positive cones for the preparations, unitary changes
on the weighted span and all bounded linear readings. The description
is equivariant under relabeling the complete measurement.
-/
namespace FromAxioms.QuantumOperations
open Matrix QuantumCone ModelOperations StateAutomorphisms KadisonWigner
open StateEffects UnitaryActions ManyBits
open scoped ComplexOrder
noncomputable section

abbrev Space (N : ℕ) := (quantumSystem N).Space
variable {N : ℕ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ

def turn (U : M) : Module.End ℝ (Space N) :=
  ((conjN U).comp (Submodule.subtype _)).codRestrict _ fun x => hermitian_mem_span (by
    have hx := (mem_span_iff _).mp x.property
    change (U * x.val * Uᴴ).IsHermitian
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hx.eq,Matrix.mul_assoc])

def turns (N : ℕ) : Submonoid (Module.End ℝ (Space N)) where
  carrier := {g | ∃ U : Matrix (Fin N) (Fin N) ℂ, Uᴴ * U = 1 ∧ g = turn U}
  one_mem' := ⟨1,by simp,LinearMap.ext fun x => Subtype.ext (conjN_one x.val).symm⟩
  mul_mem' := by
    rintro _ _ ⟨U,hu,rfl⟩ ⟨V,hv,rfl⟩
    exact ⟨_,unitary_mul hu hv,LinearMap.ext fun x => Subtype.ext (conjN_mul U V x.val).symm⟩

def family : QuantumTheory.Family quantumSystem := fun N => {
  states := {x | x.val ∈ densities (Fin N)}
  changes := turns N
  effects := {g | Set.MapsTo g {x | x.val ∈ densities (Fin N)} (Set.Icc (0 : ℝ) 1)}
  valid := fun _ h => h
  onto := by
    rintro _ ⟨U,hu,rfl⟩
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact conj_mem hu hy
    · intro hx
      exact ⟨turn Uᴴ x,conj_mem (adj_unitary hu) hx,Subtype.ext (by
        change conjN U (conjN Uᴴ x.val) = _
        rw [← conjN_mul, mul_eq_one_comm.mp hu, conjN_one])⟩ }

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin N)
local notation "A" => Matrix ι ι ℂ

def chart : Space N →ₗ[ℝ] A where
  toFun x := x.val.submatrix e e
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

omit [Fintype ι] [DecidableEq ι] in
theorem chart_apply (x : Space N) : chart e x = x.val.submatrix e e := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem chart_inj : Function.Injective (chart e) := by
  intro x y he
  apply Subtype.ext
  ext i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  exact congrArg (fun X => X a b) he

omit [Fintype ι] [DecidableEq ι] in
theorem chart_full {X : A} (hx : X.IsHermitian) : ∃ x, chart e x = X :=
  ⟨⟨_,hermitian_mem_span (hx.submatrix e.symm)⟩,
    by simp [chart_apply,submatrix_submatrix]⟩

omit [DecidableEq ι] in
theorem chart_trace (x : Space N) : (chart e x).trace = x.val.trace :=
  e.sum_comp (fun i => x.val i i)

omit [DecidableEq ι] in
theorem chart_mem (x : Space N) : chart e x ∈ densities ι ↔ x ∈ (family N).states := by
  constructor
  · intro h
    refine ⟨?_,(chart_trace e x).symm.trans h.2⟩
    have he : (chart e x).submatrix e.symm e.symm = x.val := by simp [chart_apply,submatrix_submatrix]
    rw [← he]
    exact h.1.submatrix _
  · intro h
    exact ⟨h.1.submatrix e,(chart_trace e x).trans h.2⟩

omit [DecidableEq ι] in
theorem chart_states : ⇑(chart e) '' (family N).states = densities ι := by
  ext X
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (chart_mem e x).mpr hx
  · intro h
    obtain ⟨x,rfl⟩ := chart_full e h.1.isHermitian
    exact ⟨x,(chart_mem e x).mp h,rfl⟩

theorem gate {U : A} (hu : Uᴴ * U = 1) :
    ∃ g ∈ (family N).changes, ∀ x, chart e (g x) = conjN U (chart e x) := by
  let V := U.submatrix e.symm e.symm
  have hv : Vᴴ * V = 1 := by
    rw [show V = _ from rfl,conjTranspose_submatrix,submatrix_mul_equiv,hu,submatrix_one_equiv]
  refine ⟨turn V,⟨V,hv,rfl⟩,fun x => ?_⟩
  change (V * x.val * Vᴴ).submatrix e e = U * x.val.submatrix e e * Uᴴ
  rw [← submatrix_mul_equiv _ _ _ e,← submatrix_mul_equiv _ _ _ e,
    ← conjTranspose_submatrix]
  simp [V,submatrix_submatrix]

theorem change {g} (hg : g ∈ (family N).changes) :
    ∃ U : A, Uᴴ * U = 1 ∧ ∀ x, chart e (g x) = conjN U (chart e x) := by
  obtain ⟨V,hv,rfl⟩ := hg
  refine ⟨V.submatrix e e,?_,fun x => ?_⟩
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,hv,submatrix_one_equiv]
  · change (V * x.val * Vᴴ).submatrix e e = _
    rw [conjN_apply,conjTranspose_submatrix]
    change _ = V.submatrix e e * x.val.submatrix e e * Vᴴ.submatrix e e
    rw [submatrix_mul_equiv,submatrix_mul_equiv]

omit [DecidableEq ι] in
theorem processing : Processing (family N) (chart e) := by
  intro g hg p hp
  let f : Module.Dual ℝ (Space N) := {
    toFun := fun x => ∑ i, p i * (chart e (g x) i i).re
    map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      simp only [map_smul,Matrix.smul_apply,Complex.real_smul,Complex.re_ofReal_mul,
        RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  refine ⟨f,?_,fun _ _ => rfl⟩
  intro x hx
  have ha := (chart_mem e _).mpr (moves (family N) hg hx)
  have hd (i) := (Complex.nonneg_iff.mp (ha.1.diag_nonneg (i := i))).1
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).1 (hd i))
  · have h := congrArg Complex.re ha.2
    rw [trace,Complex.re_sum,Complex.one_re] at h
    exact (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_left (hd i) (hp i).2)).trans h.le

theorem identifies_chart : Identifies (family N) (chart e) := by
  have hs := chart_states e
  have hi := chart_inj e
  have hall : AllGates (densities ι) (changes (family N) (chart e)) := by
    intro U hu
    obtain ⟨g,hg,he⟩ := gate e hu
    exact ⟨conjN U,⟨g,hg,fun x _ => (he x).symm⟩,fun _ _ => rfl⟩
  refine identifies _ _ hi hs ⟨hall,?_⟩ (exact_effects _ _ hi hs hall (processing e))
  rintro f ⟨g,hg,he⟩
  obtain ⟨U,hu,hU⟩ := change e hg
  refine ⟨U,hu,?_⟩
  rw [← hs]
  rintro _ ⟨x,hx,rfl⟩
  exact (he x hx).trans (hU x)

end
end FromAxioms.QuantumOperations
