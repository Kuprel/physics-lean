import FromAxioms.ResolventExchange

/-!
# A double application of the resolvent identity

Applying the exchange identity on both sides eliminates all
antilinear operators. The resulting equation uses only the relative
modular operator and its inverse. Neither resolvent depends on the
choice of the column vector a.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

structure Step (M : VonNeumannAlgebra H) (a b u up down : H) : Prop where
  higher : C M a b (u+up) = u
  lower : C M a b (down+u) = down
  again : ∃ w, C M a b (w+down) = w

theorem Step.paths (ha : Standard M a)
    {p q : H} (h : Step M a b u p q) :
    ∃ s r d, Link M a b u s ∧ Link M.commutant a b s p ∧
      Link M.commutant b a u r ∧ Link M b a r q ∧ Link M.commutant b a q d := by
  obtain ⟨s,f,g⟩ := (link_iff ha).mpr h.higher
  obtain ⟨r,k,l⟩ := (link_iff ha).mpr h.lower
  obtain ⟨w,hw⟩ := h.again
  obtain ⟨d,_,e⟩ := (link_iff ha).mpr hw
  exact ⟨s,r,d,f,g,l.flip,k.flip,e.flip⟩

def Double (M : VonNeumannAlgebra H) (b c : H) (k l : ℝ)
    (T X : H →L[ℂ] H) : Prop :=
  X ∈ M ∧ ∀ a, Standard M a → ∀ u p q v r s,
    Step M a b u p q → Step M a c v r s →
    ⟪v,T u⟫_ℂ =
      (k:ℂ)*((l:ℂ)*⟪r,X q⟫_ℂ + (l:ℂ)⁻¹*⟪v,X u⟫_ℂ) +
      (k:ℂ)⁻¹*((l:ℂ)*⟪v,X u⟫_ℂ + (l:ℂ)⁻¹*⟪s,X p⟫_ℂ)

/-- At the vector b itself the second graph can be taken in the
opposite algebra with b in the other slot. No inverse on a kernel
or bound on a support projection enters this identity. -/
def OnVector (M : VonNeumannAlgebra H) (b c : H) (k l : ℝ)
    (T X : H →L[ℂ] H) : Prop :=
  ∀ v r s, Step M.commutant c b v r s →
    ⟪v,T b⟫_ℂ =
      (k:ℂ)*((l:ℂ)*⟪s,X b⟫_ℂ + (l:ℂ)⁻¹*⟪v,X b⟫_ℂ) +
      (k:ℂ)⁻¹*((l:ℂ)*⟪v,X b⟫_ℂ + (l:ℂ)⁻¹*⟪r,X b⟫_ℂ)

theorem at_vector (hc : Standard M c) {k l : ℝ} {T : H →L[ℂ] H}
    (H₁ : Triple M.commutant b c k T Y) (G : Triple M b c l Y X) :
    OnVector M b c k l T X := by
  intro v r s V
  obtain ⟨i,j,_,P,Q,R,S,_⟩ := V.paths hc.swap
  have a : Link M b b b b := by
    simpa only [star_one,one_apply_eq_self] using link b b (M:=M) (B:=1) (one_mem _)
  have d : Link M.commutant b b b b := by
    simpa only [star_one,one_apply_eq_self] using link b b (M:=M.commutant) (B:=1) (one_mem _)
  have e := H₁.core (P:=1) (one_mem _)
    (x₂:=b) (by rw [VonNeumannAlgebra.commutant_commutant]; exact a) P R
  rw [VonNeumannAlgebra.commutant_commutant] at Q R
  have j₁ := congrArg (starRingEnd ℂ) (G.core (P:=1) (one_mem _) d R.flip S)
  have j₂ := congrArg (starRingEnd ℂ) (G.core (P:=1) (one_mem _) d Q P.flip)
  simp only [star_one,one_apply_eq_self] at e j₁ j₂
  simp only [map_add,map_mul,map_inv₀,Complex.conj_ofReal,inner_conj_symm] at j₁ j₂
  rw [e,j₁,j₂]

theorem twice (b : H) (hc : Standard M c) {k l : ℝ}
    (hk : 0 < k) (hl : 0 < l) {T : H →L[ℂ] H} (ht : T ∈ M) :
    ∃ X, Double M b c k l T X ∧ OnVector M b c k l T X := by
  obtain ⟨Y,H⟩ := exists_triple hc.swap (Y:=T)
    (by rw [VonNeumannAlgebra.commutant_commutant];exact ht) b hk
  obtain ⟨X,G⟩ := exists_triple hc H.1 b hl
  refine ⟨X,⟨G.1,?_⟩,at_vector hc H G⟩
  intro a ha u p q v r s U V
  obtain ⟨i,j,d,A,B,D,E,F⟩ := U.paths ha
  obtain ⟨m,n,_,P,Q,R,S,_⟩ := V.paths ha
  have e := H.identity ha.swap D
    (show Link M.commutant.commutant a b u i from by
      rw [VonNeumannAlgebra.commutant_commutant];exact A)
    (show Link M.commutant.commutant b a j q from by
      rw [VonNeumannAlgebra.commutant_commutant];exact E) R
    (show Link M.commutant.commutant a c v m from by
      rw [VonNeumannAlgebra.commutant_commutant];exact P)
  have j₁ := congrArg (starRingEnd ℂ) (G.identity ha E D.flip F P.flip Q)
  have j₂ := congrArg (starRingEnd ℂ) (G.identity ha A.flip B D S R.flip)
  simp only [map_add,map_mul,map_inv₀,Complex.conj_ofReal,inner_conj_symm] at j₁ j₂
  rw [e,j₁,j₂]

end
end FromAxioms.RelativeGraph.Resolvent
