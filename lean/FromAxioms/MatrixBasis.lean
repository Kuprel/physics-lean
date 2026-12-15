import FromAxioms.DeviceExample

/-!
# Changing the basis of a whole register

An arbitrary relabelling of the Bloch ball may reverse orientation.
Kadison–Wigner identifies the same local convention at every site
with either a change of basis or a change of basis after transposition.
The tensor product then uses a single transpose on the entire register.
-/

namespace FromAxioms.MatrixBasis
open Matrix QuantumCone QuantumOperations StateAutomorphisms KadisonWigner
open UnitaryActions ManyTables QuantumSystems
open scoped Kronecker TensorProduct
noncomputable section

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def orient (s : Bool) (X : M) : M := if s then Xᵀ else X

def BasisChange (s : Bool) (f : Space n ≃ₗ[ℝ] Space n) : Prop :=
  ∃ U : M, Uᴴ * U = 1 ∧ ∀ x, (f x).val = conjN U (orient s x.val)

theorem classify (f : Space n ≃ₗ[ℝ] Space n)
    (h : ⇑f '' (family n).states = (family n).states) : ∃ s, BasisChange s f := by
  let C := chart (Equiv.refl (Fin n))
  let Φ := C ∘ₗ f.toLinearMap ∘ₗ C.leftInverse
  have val (x : Space n) : Φ (C x) = C (f x) := by
    simp only [Φ,LinearMap.comp_apply,LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective C from chart_inj _))]
    rfl
  have e : ⇑Φ '' densities (Fin n) = densities (Fin n) := by
    rw [← chart_states (Equiv.refl (Fin n)),← Set.image_comp]
    change (⇑Φ ∘ ⇑C) '' _ = _
    rw [show ⇑Φ ∘ ⇑C = ⇑C ∘ ⇑f from funext val,Set.image_comp,h]
  obtain ⟨U,hu,eq⟩ := eq_conj_or_conj_transpose Φ e
  rcases eq with eq|eq
  · exact ⟨false,U,hu,fun x => (val x).symm.trans (eq _ ((mem_span_iff _).mp x.property))⟩
  · exact ⟨true,U,hu,fun x => (val x).symm.trans (eq _ ((mem_span_iff _).mp x.property))⟩

variable {s : Bool} {f : Space n ≃ₗ[ℝ] Space n}

theorem BasisChange.trace (h : BasisChange s f) (x : Space n) :
    (f x).val.trace = x.val.trace := by
  obtain ⟨U,hu,e⟩ := h
  rw [e,conj_trace hu]
  cases s <;> simp [orient]

theorem BasisChange.states (h : BasisChange s f) :
    ⇑f '' (family n).states = (family n).states := by
  obtain ⟨U,hu,e⟩ := h
  ext x
  rw [LinearEquiv.image_eq_preimage_symm,Set.mem_preimage]
  have a : conjN U (orient s (f.symm x).val) = x.val := by rw [← e,f.apply_symm_apply]
  constructor
  · intro hx
    change x.val ∈ densities _
    rw [← a]
    apply conj_mem hu
    cases s
    · exact hx
    · exact trans_mem hx
  · intro hx
    have h' : conjN Uᴴ x.val ∈ densities _ := conj_mem (adj_unitary hu) hx
    rw [← a,← conjN_mul,hu,conjN_one] at h'
    cases s
    · exact h'
    · change (f.symm x).valᵀ ∈ densities _ at h'
      change (f.symm x).val ∈ densities (Fin n)
      simpa only [transpose_transpose] using trans_mem h'

theorem BasisChange.push (h : BasisChange s f) {g} (hg : g ∈ (family n).changes) :
    ∃ g' ∈ (family n).changes, ∀ x, f (g x) = g' (f x) := by
  obtain ⟨U,hu,e⟩ := h
  obtain ⟨V,hv,rfl⟩ := hg
  obtain ⟨A,ha,t⟩ : ∃ A : M, Aᴴ * A = 1 ∧ ∀ X : M,
      orient s (conjN V X) = conjN A (orient s X) := by
    cases s
    · exact ⟨V,hv,fun _ => rfl⟩
    have eq : (Vᴴᵀ)ᴴ = Vᵀ := by ext; simp
    refine ⟨Vᴴᵀ,?_,?_⟩
    · rw [eq,← transpose_mul,
        hv,transpose_one]
    · intro X
      simp only [orient,if_true,conjN_apply,transpose_mul,eq,Matrix.mul_assoc]
  refine ⟨turn (U*A*Uᴴ),⟨_,unitary_mul (unitary_mul hu ha) (adj_unitary hu),rfl⟩,?_⟩
  intro x
  apply Subtype.ext
  change (f (turn V x)).val = conjN (U*A*Uᴴ) (f x).val
  rw [e,e,conjN_mul,← conjN_mul Uᴴ,hu,conjN_one,conjN_mul]
  exact congrArg (conjN U) (t x.val)

theorem BasisChange.pull (h : BasisChange s f) {g} (hg : g ∈ (family n).changes) :
    ∃ g' ∈ (family n).changes, ∀ x, f (g' x) = g (f x) := by
  obtain ⟨t,ht⟩ := classify f.symm (by
    have he := congrArg (Set.image f.symm) h.states
    rw [← Set.image_comp,show ⇑f.symm ∘ ⇑f = id from funext f.symm_apply_apply,Set.image_id] at he
    exact he.symm)
  obtain ⟨g',hg',he⟩ := ht.push hg
  refine ⟨g',hg',fun x => ?_⟩
  apply f.symm.injective
  rw [he,f.symm_apply_apply,f.symm_apply_apply]

abbrev uniform (b : Space 2 ≃ₗ[ℝ] Space 2) : Sites quantumSystem := fun _ => b

theorem assembly {b : Space 2 ≃ₗ[ℝ] Space 2} (hb : BasisChange s b) (m : ℕ) :
    BasisChange s (assemble model.tables (uniform b) m) := by
  induction m with
  | zero => exact hb
  | succ m ih =>
    obtain ⟨U,hu,e⟩ := ih
    obtain ⟨V,hv,d⟩ := hb
    refine ⟨kr U V,?_,?_⟩
    · change (kr U V)ᴴ * kr U V = 1
      rw [kr,conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
        ← mul_kronecker_mul,hu,hv,one_kronecker_one,submatrix_one_equiv]
    intro z
    let K := kronEquiv (size m) 2
    obtain ⟨t,rfl⟩ := K.surjective z
    change (K (TensorProduct.congr (assemble model.tables (uniform b) m) b
      (K.symm (K t)))).val = conjN (kr U V) (orient s (K t).val)
    rw [K.symm_apply_apply]
    induction t with
    | zero => simp [orient]
    | add x y hx hy =>
      have add (X Y : Matrix (Fin (size m * 2)) (Fin (size m * 2)) ℂ) :
          orient s (X+Y) = orient s X + orient s Y := by cases s <;> simp [orient]
      rw [map_add,map_add,Submodule.coe_add,hx,hy,map_add,Submodule.coe_add,add,map_add]
    | tmul x y =>
      rw [TensorProduct.congr_tmul]
      change kr (assemble model.tables (uniform b) m x).val (b y).val =
        conjN (kr U V) (orient s (kr x.val y.val))
      have eq : orient s (kr x.val y.val) = kr (orient s x.val) (orient s y.val) := by
        cases s <;> rfl
      rw [e,d,eq,conjN_apply,conjN_apply,conjN_apply]
      unfold kr
      rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
        conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]

open QuantumPairExample OperationalRegisters

theorem in_standard (b : Space 2 ≃ₗ[ℝ] Space 2) (m : ℕ) (x : Space (size m)) :
    matrix model.tables (uniform b) m x =
      matrix model.tables QuantumExample.sites m (assemble model.tables (uniform b) m x) := by
  rw [QuantumExample.numbered]
  rfl

/-- Binary readout and independent gates survive the same change of
basis on all sites, with no enlargement of the operations. -/
theorem devices {b : Space 2 ≃ₗ[ℝ] Space 2} (hb : BasisChange s b) :
    Devices model.tables (uniform b) pairChanges standard family := by
  have old := DeviceExample.devices
  refine ⟨?_,?_,old.circuits,?_,old.idle⟩
  · intro m hm
    rw [old.states m hm]
    ext x
    apply and_congr_right
    intro _
    change (matrix model.tables QuantumExample.sites m x).trace.re = 1 ↔ _
    rw [QuantumExample.numbered,chart_trace]
    change _ ↔ (chart (number m) (assemble model.tables (uniform b) m x)).trace.re = 1
    rw [chart_trace,(assembly hb m).trace]
  · intro m hm p hp
    obtain ⟨e,he,eq⟩ := old.read m hm p hp
    let B := assemble model.tables (uniform b) m
    have map : Set.MapsTo B (family (size m)).states (family (size m)).states :=
      fun x hx => (assembly hb m).states.subset ⟨x,hx,rfl⟩
    refine ⟨e ∘ₗ B.toLinearMap,fun x hx => (family _).valid e he (map hx),fun x hx => ?_⟩
    simp only [in_standard]
    exact eq _ (map hx)
  · intro m hm j hj R hr
    obtain ⟨g,hg,eq⟩ := old.pair m hm j hj R hr
    obtain ⟨k,hk,ek⟩ := (assembly hb m).pull hg
    refine ⟨k,hk,fun a ha A hA e x hx => ?_⟩
    rw [in_standard] at hx ⊢
    rw [ek]
    exact eq a ha A hA e _ hx

end
end FromAxioms.MatrixBasis
