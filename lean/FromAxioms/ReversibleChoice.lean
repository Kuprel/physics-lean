import FromAxioms.RegisterLocality

/-!
# Pure-state paths versus the set of all allowed changes

Keep the complex state cones, probabilities, product tables, effects and
unitary paths at every size. Allow all real-linear automorphisms of the
normalized state space as changes, including transposition at every size.
The same selected-face embeddings still work in both directions.

An identification by a different affine chart cannot hide the extra
operation. This separates the path requirement in pure-state reachability from independent
application of any allowed change to one part of an entangled system.
-/
namespace FromAxioms.ReversibleChoice
open Matrix QuantumOperations QuantumCone ModelOperations LevelFace SelectedLevels
open StateAutomorphisms UnitaryActions KadisonWigner Universal RegisterLocality
open scoped ComplexOrder Matrix.Norms.Elementwise
noncomputable section

variable {N k : ℕ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ

/-- Every pure state is still reachable by a path of permitted changes.
The equation is checked on the actual density matrices at each instant. -/
theorem pure_paths (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hx : X ∈ (densities (Fin N)).extremePoints ℝ)
    (hy : Y ∈ (densities (Fin N)).extremePoints ℝ) :
    ∃ U : ℝ → Matrix (Fin N) (Fin N) ℂ, Continuous U ∧ U 0 = 1 ∧
      (∀ t, turn (U t) ∈ (broad N).changes) ∧ conjN (U 1) X = Y := by
  rw [extremePoints_densities] at hx hy
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨U,hc,h0,_,hU,he⟩ := continuous_reversible_path _ _ hu hv
  exact ⟨U,hc,h0,fun t => includes_unitaries N
    ⟨_,Matrix.mem_unitaryGroup_iff'.mp (hU t),rfl⟩,by rw [conjN_ketbra,he]⟩

/-- In any coordinates mapping these states onto the densities the
coordinate map itself has Wigner form. -/
theorem coordinates (C : Space N →ₗ[ℝ] M)
    (hc : ⇑C '' (broad N).states = densities (Fin N)) :
    ∃ U : M, Uᴴ * U = 1 ∧
      ((∀ x ∈ (broad N).states, C x = conjN U x.val) ∨
       (∀ x ∈ (broad N).states, C x = conjN U x.valᵀ)) := by
  obtain ⟨F,hF⟩ := C.exists_extend
  have he (x : Space N) : F x.val = C x := LinearMap.congr_fun hF x
  have ho : ⇑F '' densities (Fin N) = densities (Fin N) := by
    ext A
    constructor
    · rintro ⟨X,hX,rfl⟩
      let x : Space N := ⟨X,hermitian_mem_span hX.1.isHermitian⟩
      exact hc.subset ⟨x,hX,(he x).symm⟩
    · intro hA
      obtain ⟨x,hx,rfl⟩ := hc.symm.subset hA
      exact ⟨_,hx,he x⟩
  obtain ⟨U,hu,hd⟩ := affine_wigner F.toAffineMap ho
  refine ⟨U,hu,?_⟩
  rcases hd with hd | hd
  · exact Or.inl fun x hx => (he x).symm.trans (hd _ hx)
  · exact Or.inr fun x hx => (he x).symm.trans (hd _ hx)

/-- No choice of state coordinates converts the enlarged family into
exactly the unitary dynamics, even at a single nontrivial size. -/
theorem no_chart (N : ℕ) [Nontrivial (Fin N)] :
    ¬ QuantumTheory.Reconstructed broad N := by
  rintro ⟨C,h⟩
  obtain ⟨U,hu,hd⟩ := coordinates C h.states.image_eq
  obtain ⟨V,hv,hv'⟩ := h.change _ (flip_mem N)
  apply transpose_not_unitary (unitary_mul (adj_unitary hu) (unitary_mul hv hu))
  intro A ha
  have hstep (x : Space N) (hx : x ∈ (broad N).states) :
      conjN Uᴴ (conjN V (C x)) = conjN Uᴴ (C (flip N x)) := by rw [hv' x hx]
  rw [conjN_mul,conjN_mul]
  rcases hd with hd | hd
  · let x : Space N := ⟨A,hermitian_mem_span ha.1.isHermitian⟩
    have e := hstep x ha
    rw [hd x ha,hd _ (moves _ (flip_mem N) ha),← conjN_mul Uᴴ U,hu,conjN_one] at e
    exact e
  · let x : Space N := ⟨A,hermitian_mem_span ha.1.isHermitian⟩
    have hx : flip N x ∈ (broad N).states := moves _ (flip_mem N) ha
    have e := hstep _ hx
    rw [hd _ hx,hd _ (moves _ (flip_mem N) hx),← conjN_mul Uᴴ U,hu,conjN_one] at e
    change conjN Uᴴ (conjN V (conjN U Aᵀᵀ)) = Aᵀᵀᵀ at e
    simpa only [transpose_transpose] using e


/-- All face-preserving changes of the bigger system restrict if
the smaller system allows all state symmetries. -/
theorem restrict_all (j : Space k →ₗ[ℝ] Space N) (hi : Function.Injective j) :
    RegisterLocality.Restricts (broad k) (broad N) j := by
  intro f _ hf
  let g := j.leftInverse ∘ₗ f ∘ₗ j
  have he (x) (hx : x ∈ (broad k).states) : f (j x) = j (g x) := by
    obtain ⟨y,_,hy⟩ := hf.subset ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change f (j x) = j (j.leftInverse (f (j x)))
    rw [← hy,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)]
  refine ⟨g,?_,he⟩
  change ⇑g '' (broad k).states = (broad k).states
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,hz'⟩ := hf.subset ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (hi (hz'.trans (he _ hx))) ▸ hz
  · intro hy
    obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := hf.symm.subset ⟨y,hy,rfl⟩
    exact ⟨x,hx,hi ((he x hx).symm.trans hx')⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At all sizes the same embedded block carries exactly the smaller
states, changes and effects. Transpose extends by global transpose. -/
theorem all_faces (d : ι ≃ Fin N) (e : Fin k ↪ ι) :
    ∃ j, LevelIdentification (broad k) (broad N) (chart d) e j := by
  obtain ⟨j,hj,hface⟩ := QuantumFaces.face_with_chart d e
  have hi : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply pad_injective e
    rw [← hj,← hj,h]
  have ht (x : Space k) : flip N (j x) = j (flip k x) := by
    apply chart_inj d
    change (chart d (j x))ᵀ = _
    rw [hj,hj,pad_transpose]
    rfl
  refine ⟨j,hface.faithful,hface.face,?_,restrict_all j hi,
    hface.extendTest,hface.restrictTest⟩
  intro g hg
  let d' := Equiv.refl (Fin k)
  have ho : ⇑(chart d' ∘ₗ g) '' (broad k).states = densities (Fin k) := by
    rw [LinearMap.coe_comp,Set.image_comp,(broad k).onto _ hg]
    exact chart_states _
  obtain ⟨U,hu,hd⟩ := coordinates _ ho
  obtain ⟨f,hf,he⟩ := hface.extend (turn U) ⟨_,hu,rfl⟩
  rcases hd with hd | hd
  · refine ⟨f,includes_unitaries N hf,fun x hx => ?_⟩
    rw [he _ hx]
    exact congrArg j (Subtype.ext (hd x hx).symm)
  · refine ⟨f * flip N,(broad N).changes.mul_mem (includes_unitaries N hf) (flip_mem N),?_⟩
    intro x hx
    change f (flip N (j x)) = _
    rw [ht,he _ (moves _ (flip_mem k) hx)]
    exact congrArg j (Subtype.ext (hd x hx).symm)

end
end FromAxioms.ReversibleChoice
