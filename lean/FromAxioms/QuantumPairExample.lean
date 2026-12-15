import FromAxioms.QuantumOperations

/-!
# The pair inputs on the concrete weighted quantum tables
-/
namespace FromAxioms.QuantumPairExample
open Matrix QuantumReadings QuantumSystems QuantumCone BitCoords QubitFromModel
open ThreeDimensions TwoBits Turns PairTables PairWigner PairGroup PairGates
open StateAutomorphisms KadisonWigner UnitaryActions LevelFace AnyLevels
open scoped ComplexOrder Kronecker
noncomputable section

abbrev standard : Chart := LinearEquiv.refl ℝ _
abbrev axesChart := labels.toAffineEquiv
abbrev pairChanges := model.changes axesChart

theorem exact_pair : Exact pairChanges standard := by
  constructor
  · intro U hu
    let u : Matrix.unitaryGroup Index ℂ := ⟨U,Matrix.mem_unitaryGroup_iff'.mpr hu⟩
    exact ⟨hu,QuantumChanges.rep u,⟨u,rfl⟩,fun A ha =>
      QuantumChanges.rep_apply u A ha.1.isHermitian ha.2⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨u.val,Matrix.mem_unitaryGroup_iff'.mp u.property,fun A ha =>
      QuantumChanges.rep_apply u A ha.1.isHermitian ha.2⟩

def right : Fin 2 ↪ Index := ⟨fun i => (0,i),fun _ _ h => congrArg Prod.snd h⟩

theorem right_pad (A : Q) : padN right A = basisP (0 : Fin 2) ⊗ₖ A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have hr (a : Fin 2) : right a = (0,a) := rfl
  simp [pad_apply, inclusion, hr, Matrix.mul_apply, basisP_eq, Matrix.single_apply,
    Fin.sum_univ_two, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

theorem restriction : Restricts pairChanges standard := by
  intro R hr f hf h
  obtain ⟨U,hu,he⟩ := exact_pair.2 R hr
  have hm : Set.MapsTo f (densities (Fin 2)) (densities (Fin 2)) :=
    fun X hx => hf.subset ⟨X,hx,rfl⟩
  have hblock (X) (hx : X ∈ densities (Fin 2)) :
      conjN U (padN right X) = padN right (f X) := by
    apply point_inj (J := standard) (conj_mem hu (pad_mem right hx)) (pad_mem right (hm hx))
    rw [← he _ (pad_mem right hx),right_pad,right_pad,h _ hx]
  obtain ⟨hv,he'⟩ := restrict_unitary right hm hblock
  let V := block right U
  have hunit : ((1 : Q) ⊗ₖ V)ᴴ * (1 ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,one_mul,
      show Vᴴ * V = 1 from hv,one_kronecker_one]
  obtain ⟨_,T,ht,hT⟩ := exact_pair.1 _ hunit
  refine ⟨T,ht,fun X hx A ha => ?_⟩
  rw [hT _ (product_mem hx ha),he' ha,conjN_apply,conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul,conjTranspose_one,one_mul,mul_one]
  rfl

theorem coordinates : Coordinates model axesChart := by
  have h0 : axesChart 0 = 0 := labels.map_zero
  have hc (g) : rotate g 0 = 0 := map_zero _
  have hgroup : Set.range (coordMatrix rotate axesChart) = rotationsThree := by
    have e (g : Matrix.specialOrthogonalGroup (Coord 2) ℝ) :
        coordMatrix rotate axesChart g = g.val := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [coordMatrix_apply]
      change labels (rotate g (labels.symm _)) = _
      rw [rotate_apply,labels.apply_symm_apply]
    ext R
    constructor
    · rintro ⟨g,rfl⟩
      rw [e]; exact g.property
    · exact fun hr => ⟨⟨R,hr⟩,e _⟩
  have hp : axesChart model.shared.poleState = pole 2 := labels.apply_symm_apply _
  refine ⟨by rw [finrank_euclideanSpace_fin],QuantumCone.K_eq 2,labels_ball,hp,
    by rw [hgroup]; exact rotations_bitGroup,?_,
    pairStates_products _ _ axesChart labels_ball model.positive,
    sharedIsBit_of_properFace _ _ axesChart labels_ball model.positive model.shared hp model.inside,
    fun _ hx _ hy => product_mem_pairStates _ _ axesChart labels_ball hx hy⟩
  rintro _ ⟨g,rfl⟩ _ ⟨r,rfl⟩
  exact localPair_mem _ _ axesChart model.inside model.action rotate h0 hc model.local_changes g r

end
end FromAxioms.QuantumPairExample
