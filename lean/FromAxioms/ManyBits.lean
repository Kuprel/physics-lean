import FromAxioms.RegisterPair
import FromAxioms.PairGroup

/-!
# Preparations and changes of a finite register

Only one product outcome is needed for the positivity argument. Rotating
it tests every direction. the subspace conditions is used on a four-outcome face to determine
the orientation of a change.
-/
namespace FromAxioms.ManyBits
open Matrix Universal ManyBitPauli ManyQubitGroup RegisterPair UnitaryActions
open StateAutomorphisms KadisonWigner PairGates PairWigner PairGroup
open scoped ComplexOrder
noncomputable section

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

structure Laws (S : Set M) (G : Set (M → M)) : Prop where
  one : id ∈ G
  comp : ∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G
  onto : ∀ f ∈ G, f '' S = S
  affine : ∀ f ∈ G, ∃ a : M →ᵃ[ℝ] M, Set.EqOn f a S

def Implements (S : Set M) (G : Set (M → M)) (U : M) : Prop :=
  ∃ f ∈ G, Set.EqOn f (conjN U) S

def AllGates (S : Set M) (G : Set (M → M)) : Prop :=
  ∀ U : M, Uᴴ * U = 1 → Implements S G U

def ExactGroup (G : Set (M → M)) : Prop :=
  AllGates (densities ι) G ∧
    ∀ f ∈ G, ∃ U : M, Uᴴ * U = 1 ∧ Set.EqOn f (conjN U) (densities ι)

variable {S : Set (Matrix ι ι ℂ)} {G : Set (Matrix ι ι ℂ → Matrix ι ι ℂ)}

omit [DecidableEq ι] in
theorem Laws.moves (hg : Laws S G) {U : M} (h : Implements S G U) :
    Set.MapsTo (conjN U) S S := by
  obtain ⟨f,hf,he⟩ := h
  intro A ha
  rw [← he ha]
  exact hg.onto _ hf ▸ (show f A ∈ f '' S from ⟨_,ha,rfl⟩)

theorem rotate (i : ι) (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ U : M, Uᴴ * U = 1 ∧ conjN U (basisP i) = ketbra v v := by
  obtain ⟨U,_,_,_,hu,he⟩ := continuous_reversible_path (Pi.single i 1) v (by simp) hv
  exact ⟨U 1, Matrix.mem_unitaryGroup_iff'.mp (hu 1), by rw [basisP, conjN_ketbra, he]⟩

theorem states_of_rotations (hg : Laws S G) (hall : AllGates S G) (hc : Convex ℝ S)
    (hh : ∀ A ∈ S, A.IsHermitian ∧ A.trace = 1) (i : ι) (hi : basisP i ∈ S)
    (hp : ∀ A ∈ S, 0 ≤ (A * basisP i).trace.re) : S = densities ι := by
  apply Set.Subset.antisymm
  · intro A ha
    refine ⟨positive_of_pure (hh A ha).1 (fun v hv => ?_), (hh A ha).2⟩
    obtain ⟨U,hu,he⟩ := rotate i v hv
    have h := hp _ (hg.moves (hall _ (adj_unitary hu)) ha)
    rw [← he, ← conj_trace (adj_unitary hu), conj_mul (adj_unitary hu), ← conjN_mul Uᴴ,
      hu, conjN_one]
    exact h
  · intro A ha
    obtain ⟨p,v,hp',hs,hv,he⟩ := mixture_of_pure_states A ha.1 ha.2
    simp only [Complex.coe_smul] at he
    rw [he]
    refine hc.sum_mem (fun k _ => hp' k) hs (fun k _ => ?_)
    obtain ⟨U,hu,he'⟩ := rotate i _ (hv k)
    rw [← he']
    exact hg.moves (hall _ hu) hi

/-- Wigner's second alternative can only occur if plain transposition acts. -/
theorem exact_of_no_transpose (hg : Laws (densities ι) G)
    (hall : AllGates (densities ι) G)
    (hn : ∀ f ∈ G, (∀ A ∈ densities ι, f A = Aᵀ) → False) : ExactGroup G := by
  refine ⟨hall,fun f hf => ?_⟩
  obtain ⟨a,ha⟩ := hg.affine f hf
  have ho : ⇑a '' densities ι = densities ι := (Set.EqOn.image_eq ha).symm.trans (hg.onto f hf)
  obtain ⟨U,hu,h⟩ := affine_wigner a ho
  rcases h with h | h
  · exact ⟨U,hu,fun A hA => (ha hA).trans (h A hA)⟩
  obtain ⟨g,hg',he⟩ := hall _ (adj_unitary hu)
  exfalso
  apply hn _ (hg.comp _ hg' _ hf)
  intro A hA
  have he' : f A = conjN U Aᵀ := (ha hA).trans (h A hA)
  rw [Function.comp_apply, he', he (conj_mem hu (trans_mem hA)), ← conjN_mul, hu, conjN_one]

end

variable {m : ℕ} {S : Set (Register m)} {G : Set (Register m → Register m)}

def PairLocality (S : Set (Register m)) (G : Set (Register m → Register m)) : Prop :=
  ∀ i j : Fin m, ∀ h : i ≠ j, ∀ V : PairMat, Vᴴ * V = 1 → Implements S G (onPair h V)

theorem all_gates (hm : 2 ≤ m) (hg : Laws S G) (hl : PairLocality S G) : AllGates S G := by
  have hs : PairSteps (gates S G hg.one hg.comp) := by
    apply pairSteps_of_local hm
    intro i j h V hv
    exact ⟨onPair_unitary h hv,hg.moves (hl i j h V hv),hl i j h V hv⟩
  intro U hu
  obtain ⟨c,hc,V,hv,rfl⟩ := unitary_of_two_qubit hs hu
  unfold Implements
  rw [phase_eq hc]
  exact hv.2.2

theorem manyBits_states_eq (hm : 2 ≤ m) (hg : Laws S G) (hl : PairLocality S G)
    (hc : Convex ℝ S) (hh : ∀ A ∈ S, A.IsHermitian ∧ A.trace = 1)
    (hi : basisP (0 : Bits m) ∈ S) (hp : ∀ A ∈ S, 0 ≤ (A * basisP (0 : Bits m)).trace.re) :
    S = densities (Bits m) ∧ AllGates S G :=
  ⟨states_of_rotations hg (all_gates hm hg hl) hc hh (0 : Bits m) hi hp, all_gates hm hg hl⟩

/-- On a chosen four-outcome face a reversible change of that face
is a change of the pair from the model. -/
def RestrictsPair (G : Set (Register m → Register m)) (e : Mat → Register m)
    (D : PairFromModel.Changes) (J : Chart) : Prop :=
  ∀ f ∈ G, ∀ g : Mat → Mat, g '' densities Index = densities Index →
    (∀ A ∈ densities Index, f (e A) = e (g A)) → ∃ T ∈ D, Runs J T g

theorem manyBits_group_eq (hg : Laws (densities (Bits m)) G)
    (hall : AllGates (densities (Bits m)) G)
    {D : PairFromModel.Changes} {J : Chart} (hd : Exact D J)
    {e : Mat → Register m} (hm : Set.MapsTo e (densities Index) (densities (Bits m)))
    (he : ∀ A, (e A)ᵀ = e Aᵀ) (hr : RestrictsPair G e D J) : ExactGroup G := by
  apply exact_of_no_transpose hg hall
  intro f hf ht
  obtain ⟨T,hT,h⟩ := hr f hf (fun A => Aᵀ) transpose_densities
    (fun A ha => (ht _ (hm ha)).trans (he A))
  obtain ⟨U,hu,hU⟩ := hd.2 T hT
  have eq (A : Mat) (ha : A ∈ densities Index) : conjN U A = Aᵀ :=
    point_inj (conj_mem hu ha) (trans_mem ha) ((hU A ha).symm.trans (h A ha))
  obtain ⟨X,hx,Y,hy,Z,hz,hne⟩ := asymmetric_pair
  apply hne
  rw [← triple_trace hu, eq _ hx, eq _ hy, eq _ hz, triple_transpose]

end
end FromAxioms.ManyBits
