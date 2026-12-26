import math.LatticeResolvent

/-!
# The complete occupation basis and exact spectral multiplicities

The energy eigenspace on the Hilbert domain consists of all vectors
supported on the corresponding list of occupation numbers. No rational
independence of frequencies is required.
-/
namespace Theory.LatticeSpectrum
noncomputable section
open DiagonalEnergy CompletedFock QuantumField Filter Topology
open scoped InnerProductSpace

variable {M : Type*} [Fintype M] (ω : M → ℝ)

def basis (M : Type*) : HilbertBasis (M →₀ ℕ) ℂ (Hilbert M) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

omit [Fintype M] in
theorem basis_ket [DecidableEq M] (s : M →₀ ℕ) : basis M s = ket s 1 :=
  (basis M).repr_self s

theorem basis_eigen (s : M →₀ ℕ) : ∃ h : basis M s ∈ (H ω).domain,
    H ω ⟨basis M s,h⟩ = (level ω s : ℂ) • basis M s := by
  classical
  rw [basis_ket]
  refine ⟨ket_mem _ _ _,?_⟩
  rw [energy_ket]
  apply lp.ext
  funext i
  change ket s ((level ω s : ℂ) * 1) i = (level ω s : ℂ) * ket s 1 i
  by_cases hi : i = s <;> simp [ket,lp.single_apply,hi]

def eigenspace (E : ℝ) : Submodule ℂ (Hilbert M) where
  carrier := {x | ∀ s, level ω s ≠ E → x s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy s h := by
    change x s + y s = 0
    rw [hx s h,hy s h,zero_add]
  smul_mem' c x hx s h := by
    change c * x s = 0
    rw [hx s h,mul_zero]

theorem eigen_iff (E : ℝ) (x : Hilbert M) :
    x ∈ eigenspace ω E ↔ ∃ h : x ∈ (H ω).domain, H ω ⟨x,h⟩ = (E : ℂ) • x := by
  constructor
  · intro hx
    have he : (fun s => (level ω s : ℂ) * x s) = ⇑((E : ℂ) • x) := by
      funext s
      change (level ω s : ℂ) * x s = (E : ℂ) * x s
      by_cases h : level ω s = E
      · rw [h]
      · rw [hx s h,mul_zero,mul_zero]
    refine ⟨?_,lp.ext he⟩
    change Memℓp (fun s => (level ω s : ℂ) * x s) 2
    rw [he]
    exact (lp.memℓp ((E : ℂ) • x))
  · rintro ⟨h,he⟩ s hn
    have hh : (level ω s : ℂ) * x s = (E : ℂ) * x s :=
      congrArg (fun y : Hilbert M => y s) he
    exact (mul_eq_zero.mp (show ((level ω s : ℂ) - E) * x s = 0 by
      rw [sub_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hn))

abbrev Patterns (E : ℝ) := {s : M →₀ ℕ // level ω s = E}

theorem finite_patterns (hw : ∀ i, 0 < ω i) (E : ℝ) : Finite (Patterns ω E) :=
  ((finitely_many_levels_below ω hw E).subset
    (show {s | level ω s = E} ⊆ {s | level ω s ≤ E} from fun _ h => le_of_eq h)).to_subtype


def restrictLevel (E : ℝ) : eigenspace ω E →ₗ[ℂ] (Patterns ω E → ℂ) where
  toFun x s := x.val s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinates (hw : ∀ i, 0 < ω i) (E : ℝ) :
    Function.Bijective (restrictLevel ω E) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply lp.ext
    funext s
    by_cases hs : level ω s = E
    · exact congrFun h ⟨s,hs⟩
    · exact (x.property s hs).trans (y.property s hs).symm
  · classical
    intro f
    let v : (M →₀ ℕ) → ℂ := fun s => if h : level ω s = E then f ⟨s,h⟩ else 0
    have hm : Memℓp v 2 := by
      apply Memℓp.of_exponent_ge (q := 0) _ (by simp)
      apply memℓp_zero
      apply (finitely_many_levels_below ω hw E).subset
      intro s hs
      by_contra hh
      exact hs (dite_eq_right (show level ω s ≠ E from fun he => hh he.le))
    have he : (⟨v,hm⟩ : Hilbert M) ∈ eigenspace ω E := fun _ h => dite_eq_right h
    refine ⟨⟨⟨v,hm⟩,he⟩,funext fun s => ?_⟩
    change v s.val = f s
    simp [v,s.property]

theorem multiplicity (hw : ∀ i, 0 < ω i) (E : ℝ) :
    FiniteDimensional ℂ (eigenspace ω E) ∧
    Module.finrank ℂ (eigenspace ω E) = Nat.card (Patterns ω E) := by
  let := finite_patterns ω hw E
  let := Fintype.ofFinite (Patterns ω E)
  let e := LinearEquiv.ofBijective _ (coordinates ω hw E)
  exact ⟨e.symm.finiteDimensional,by rw [e.finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]⟩


/-- The self-adjoint realization of every positive lattice stiffness has
the finite occupation core, compact resolvent and the indicated complete
orthonormal system. The dimension count includes all coincidences. -/
theorem lattice_spectrum [DecidableEq M] (K : Matrix M M ℝ) (hK : K.PosDef) :
    ∃ (O : Matrix M M ℝ) (ν : M → ℝ) (hν : ∀ i, 0 < ν i),
      K = O * Matrix.diagonal (fun k => ν k ^ 2) * O.transpose ∧
      hamiltonian K (siteQ O ν) (siteP O ν) = algebraic ν ∧
      IsSelfAdjoint (H ν) ∧
      closure (LinearMap.range (polynomialGraph ν) : Set (Hilbert M × Hilbert M)) =
        ((H ν).graph : Set (Hilbert M × Hilbert M)) ∧
      IsCompactOperator ⇑(resolvent ν hν) ∧
      (∀ x, H ν ⟨resolvent ν hν x,image ν hν x⟩ + resolvent ν hν x = x) ∧
      (∀ x : (H ν).domain, resolvent ν hν (H ν x + x.val) = x.val) ∧
      (∀ s, ∃ h : basis M s ∈ (H ν).domain,
        H ν ⟨basis M s,h⟩ = (level ν s : ℂ) • basis M s) ∧
      ∀ E, FiniteDimensional ℂ (eigenspace ν E) ∧
        Module.finrank ℂ (eigenspace ν E) = Nat.card (Patterns ν E) := by
  obtain ⟨O,ν,ho,ho',hw,hk⟩ := normal_modes_exist K hK
  exact ⟨O,ν,hw,hk,site_hamiltonian K O ho ho' ν hw hk,self_adjoint _,core ν,
    compact_resolvent ν hw,inverse_right ν hw,inverse_left ν hw,basis_eigen ν,
    multiplicity ν hw⟩


end
end Theory.LatticeSpectrum
