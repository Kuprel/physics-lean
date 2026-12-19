import math.MatrixInclusions
import math.ZeroSections

/-!
# All faithful one-level sections of quantum states

The linear functional defining a normalized section need not have been
listed as a test. Its zero set, when faithfully parametrized by a quantum
system with one fewer level, is still the face orthogonal to a ray.
This permits arbitrary intermediate functionals in nested inclusions.
-/
namespace Theory.QuantumSections
noncomputable section
open Matrix QuantumCone QuantumOperations MatrixInclusions StateAutomorphisms
open RegisterExtension StateEffects KadisonWigner ManyBitPauli Module Set
open scoped ComplexOrder

variable {n k : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- A nonzero positive functional has a direction which every state
in its kernel must annihilate. -/
theorem common_null {q : Dual ℝ (Space n)}
    (nonneg : ∀ x ∈ (quantumSystem n).cone, 0 ≤ q x)
    (pos : ∃ x ∈ (family n).states, 0 < q x) :
    ∃ v : Fin n → ℂ, star v ⬝ᵥ v = 1 ∧
      ∀ y ∈ (family n).states, q y = 0 → y.val *ᵥ v = 0 := by
  obtain ⟨F,hF⟩ := q.exists_extend
  obtain ⟨E,hE,h⟩ := affine_trace F.toAffineMap
  have eval (x) (hx : x ∈ (family n).states) :
      q x = (E * x.val).trace.re := (LinearMap.congr_fun hF x).symm.trans (h hx)
  have psd : E.PosSemidef := by
    apply positive_of_pure hE
    intro u hu
    let y : Space n := ⟨Universal.ketbra u u,hermitian_mem_span (ketbra_mem hu).1.isHermitian⟩
    exact (nonneg y (ketbra_mem hu).1).trans_eq (eval y (ketbra_mem hu))
  let a : Space n := ⟨E,hermitian_mem_span hE⟩
  have mem : a ∈ (quantumSystem n).cone := psd
  have ne : a ≠ 0 := by
    obtain ⟨x,hx,hpos⟩ := pos
    intro zero
    have e : E = 0 := congrArg Subtype.val zero
    rw [eval _ hx,e,zero_mul,trace_zero,Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  let w := MatrixLabs.weight n
  obtain ⟨b,hb,e⟩ := Apart.normalize w mem ne
  have norm : b.val ∈ densities (Fin n) := (MatrixLabs.normalized n).subset hb
  obtain ⟨v,hv⟩ := PerfectReadout.unit_column norm
  refine ⟨b.val *ᵥ v,hv,fun y hy zero => ?_⟩
  have t : (E * y.val).trace = 0 := by
    rw [← trace_real hE hy.1.isHermitian,← eval y hy,zero,Complex.ofReal_zero]
  have u : y.val * E = 0 := Capacity.mul_eq_zero_of_trace_mul_eq_zero _ _ psd hy.1 t
  have eq : E = w.total a • b.val := congrArg Subtype.val e
  rw [eq,Matrix.mul_smul,smul_eq_zero] at u
  rw [mulVec_mulVec,u.resolve_left (w.pos _ mem ne).ne',zero_mulVec]

theorem avoid {v : Fin (k+1) → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ∃ i : Space k →ₗ[ℝ] Space (k+1), Inclusion i ∧
      ∀ y ∈ (family (k+1)).states, y.val *ᵥ v = 0 → y ∈ ⇑i '' (family k).states := by
  obtain ⟨U,_,_,_,unit,h⟩ := Universal.continuous_reversible_path (Pi.single 0 1) v (by simp) hv
  obtain ⟨i,hi,face⟩ := orthogonal_image (Matrix.mem_unitaryGroup_iff'.mp (unit 1))
  refine ⟨i,hi,fun y hy null => ?_⟩
  rw [face]
  refine ⟨hy,?_⟩
  have zero : conjN (U 1)ᴴ y.val *ᵥ (Pi.single 0 1) = 0 := by
    rw [conjN_apply,conjTranspose_conjTranspose,← mulVec_mulVec,h,← mulVec_mulVec,
      null,mulVec_zero]
  have eq := congrFun zero 0
  simpa using congrArg Complex.re eq

/-- A linear image of the right dimension contained in a standard
face has the entire span of that face. The zero-set equation then
recovers equality of the normalized images. -/
theorem image_eq {i j : Space k →ₗ[ℝ] Space n} {p : Dual ℝ (Space n)}
    (hi : Inclusion i) (inj : Function.Injective j)
    (face : ⇑j '' (family k).states = {y ∈ (family n).states | p y = 0})
    (sub : ⇑j '' (family k).states ⊆ ⇑i '' (family k).states) :
    ⇑j '' (family k).states = ⇑i '' (family k).states := by
  have le := Submodule.span_mono (R := ℝ) sub
  rw [Submodule.span_image,Submodule.span_image,states_span,Submodule.map_top,
    Submodule.map_top] at le
  have eq := Submodule.eq_of_le_of_finrank_eq le
    ((LinearMap.finrank_range_of_inj inj).trans
      (LinearMap.finrank_range_of_inj hi.injective).symm)
  have zero : p ∘ₗ j = 0 := by
    apply LinearMap.ext_on (states_span k)
    exact fun x hx => (face.subset (mem_image_of_mem _ hx)).2
  refine Subset.antisymm sub ?_
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx⟩ := eq.ge (LinearMap.mem_range_self i y)
  exact face.symm.subset ⟨hi.states hy,by rw [← hx]; exact LinearMap.congr_fun zero x⟩

/-- The omitted outcome can be signed and need not be part of a complete
readout. The hypotheses still force an isometric or conjugate-isometric
inclusion. -/
theorem inclusion (hk : 1 ≤ k) {j : Space k →ₗ[ℝ] Space (k+1)}
    {p : Dual ℝ (Space (k+1))} (faithful : InjOn j (family k).states)
    (face : ⇑j '' (family k).states = {y ∈ (family (k+1)).states | p y = 0}) :
    Inclusion j := by
  have inj := StateCount.System.injective j (WeightedOmission.faithful
    (MatrixLabs.normalized k).symm (MatrixLabs.normalized (k+1)).symm ⟨faithful,face⟩)
  have thin : finrank ℝ (LinearMap.range j) + 1 < (quantumSystem (k+1)).count := by
    rw [LinearMap.finrank_range_of_inj inj, count_eq]
    change (quantumSystem k).count + 1 < _
    rw [count_eq]
    nlinarith
  have zeros (x) (hx : x ∈ Apart.base (MatrixLabs.weight (k+1))) (zero : p x = 0) :
      x ∈ LinearMap.range j := by
    obtain ⟨y,_,e⟩ := face.symm.subset ⟨(MatrixLabs.normalized _).subset hx,zero⟩
    exact ⟨y,e⟩
  obtain ⟨q,eq,nonneg,pos⟩ := ZeroSections.oriented _ thin zeros
  rw [MatrixLabs.normalized] at pos
  obtain ⟨v,hv,null⟩ := common_null nonneg pos
  obtain ⟨i,hi,into⟩ := avoid hv
  apply hi.of_image
  apply image_eq hi inj face
  intro y hy
  obtain ⟨mem,zero⟩ := face.subset hy
  exact into _ mem (null y mem ((eq y).mpr zero))

end
end Theory.QuantumSections
