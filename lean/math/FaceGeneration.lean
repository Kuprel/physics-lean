import math.BlockGeneration
import math.UnitaryLifts

/-!
# Extending a unitary action on an orthogonal hyperplane

The smaller controls, the extension property and the state sets
determine the action on the face. The chart may use either convention
for complex conjugation. The omitted ray has no prescribed phase.
-/
namespace Theory.FaceGeneration
noncomputable section
open Matrix QuantumOperations ModelOperations QuantumCone RegisterLocality
open MatrixInclusions KadisonWigner UnitaryActions StateAutomorphisms
open RayPermutations PhasePairs ControlDescent
open scoped ComplexOrder

variable {k n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

variable {W V T : Matrix (Fin n) (Fin n) ℂ} {i j : Fin n}

theorem coordinate (hw : Wᴴ * W = 1) (move : conjN W (basisP i) = basisP j)
    (X : M) : conjN Wᴴ X i i = X j j := by
  have eq := conj_trace hw (basisP i * conjN Wᴴ X)
  rw [conj_mul hw,move,← conjN_mul,mul_eq_one_comm.mp hw,conjN_one,
    basisP_eq,basisP_eq,trace_single_mul,trace_single_mul,one_smul,one_smul] at eq
  exact eq.symm

theorem slide (hw : Wᴴ * W = 1) (V X : M) :
    conjN Wᴴ (conjN (conjN W V) X) = conjN V (conjN Wᴴ X) := by
  rw [← conjN_mul,conjN_apply W V,← Matrix.mul_assoc,← Matrix.mul_assoc,hw,one_mul,conjN_mul]

theorem conjugate (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    (conjN W V)ᴴ * conjN W V = 1 := by
  rw [conjN_apply]
  exact unitary_mul (unitary_mul hw hv) (adj_unitary hw)

def face (W : M) (i : Fin n) : Set (Space n) :=
  {y ∈ (family n).states | (conjN Wᴴ y.val i i).re = 0}

/-- Each choice of a ray is the first entry of some orthonormal basis. -/
theorem reindex (hw : Wᴴ * W = 1) (i j : Fin n) :
    ∃ U : M, Uᴴ * U = 1 ∧ face W i = face U j := by
  let p := Equiv.swap j i
  let S := p⁻¹.permMatrix ℂ
  have a : Moves S p := permutation p
  have step : conjN S (basisP j) = basisP i := by rw [a.ray,show p j = i by simp [p]]
  refine ⟨W * S,unitary_mul hw a.unitary,?_⟩
  ext y
  simp only [face,Set.mem_ofPred_eq,conjTranspose_mul,conjN_mul,coordinate a.unitary step]

theorem fixed_iff (hw : Wᴴ * W = 1) (ht : Tᴴ * T = 1)
    (fix : conjN T (basisP i) = basisP i) (x : Space n) :
    turn (conjN W T) x ∈ face W i ↔ x ∈ face W i := by
  have back : conjN Tᴴ (basisP i) = basisP i := by
    simpa only [← conjN_mul,ht,conjN_one] using (congrArg (conjN Tᴴ) fix).symm
  have diag := coordinate (adj_unitary ht) back (conjN Wᴴ x.val)
  rw [conjTranspose_conjTranspose] at diag
  have unit := conjugate hw ht
  have mem : turn (conjN W T) x ∈ (family n).states ↔ x ∈ (family n).states := by
    refine ⟨fun h => ?_,fun h => moves (family n) (g := turn (conjN W T)) ⟨_,unit,rfl⟩ h⟩
    simpa only [PerfectReadout.undo unit] using
      (moves (family n) (show turn (conjN W T)ᴴ ∈ (family n).changes from
        ⟨_,adj_unitary unit,rfl⟩) h)
  change (_ ∧ (conjN Wᴴ (conjN (conjN W T) x.val) i i).re = 0) ↔ _ ∧ _
  rw [slide hw,diag,mem]

theorem onto (hw : Wᴴ * W = 1) (ht : Tᴴ * T = 1)
    (fix : conjN T (basisP i) = basisP i) :
    ⇑(turn (conjN W T)) '' face W i = face W i := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (fixed_iff hw ht fix _).mpr hy
  intro hx
  have red := PerfectReadout.redo (conjugate hw ht) x
  exact ⟨_,(fixed_iff hw ht fix _).mp (red.symm ▸ hx),red⟩

variable {L : Operations (Space k)} {R : Operations (Space (k+1))}

/-- A specified motion of the face needs the extension of a single
smaller gate. The gate depends only on the target and chart. -/
theorem request {B S : Matrix (Fin (k+1)) (Fin (k+1)) ℂ} (hb : Bᴴ * B = 1)
    {l : Fin (k+1)} {j : Space k →ₗ[ℝ] Space (k+1)} (hj : Inclusion j)
    (im : ⇑j '' (family k).states = face B l)
    (hs : Sᴴ * S = 1) (fix : conjN S (basisP l) = basisP l) :
    ∃ g ∈ (family k).changes, ∀ R : Operations (Space (k+1)),
      R.states = (family (k+1)).states → UnitaryLifts.Lift R j g →
        ∃ A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ, Aᴴ * A = 1 ∧ allows R B A ∧
          ∀ X ∈ densities (Fin (k+1)), X l l = 0 → conjN A X = conjN S X := by
  obtain ⟨g,hg,agree⟩ := UnitaryLifts.agree hj (conjugate hb hs)
    (by rw [im]; exact onto hb hs fix)
  refine ⟨_,hg,fun R large test => ?_⟩
  obtain ⟨A,a,ha,eq⟩ := agree R large test
  refine ⟨conjN Bᴴ A,conjugate (adj_unitary hb) a,?_,?_⟩
  · unfold allows
    rwa [← conjN_mul,mul_eq_one_comm.mp hb,conjN_one]
  intro X hx off
  let x : Space (k+1) := ⟨X,QuantumCone.hermitian_mem_span hx.1.isHermitian⟩
  have m : turn B x ∈ ⇑j '' (family k).states := by
    rw [im]
    refine ⟨conj_mem hb hx,?_⟩
    change (conjN Bᴴ (conjN B X) l l).re = 0
    rw [← conjN_mul,hb,conjN_one,off,Complex.zero_re]
  have h := congrArg (fun y => conjN Bᴴ y.val) (eq _ m)
  change conjN Bᴴ (conjN A (conjN B X)) = conjN Bᴴ (conjN (conjN B S) (conjN B X)) at h
  rw [slide hb,← conjN_mul Bᴴ B,hb,conjN_one] at h
  rw [conjN_apply Bᴴ A,conjTranspose_conjTranspose,conjN_mul,conjN_mul]
  exact h

theorem on_face (small : L.states = (family k).states) (large : R.states = (family (k+1)).states)
    (all : (family k).changes ≤ L.changes)
    {B : Matrix (Fin (k+1)) (Fin (k+1)) ℂ} (hb : Bᴴ * B = 1)
    {l : Fin (k+1)} {j : Space k →ₗ[ℝ] Space (k+1)} (hj : Inclusion j)
    (im : ⇑j '' (family k).states = face B l) (ext : Extends L R j) :
    BlockGeneration.OnFace R B l := by
  intro S hs fix
  obtain ⟨g,hg,get⟩ := request hb hj im hs fix
  apply get R large
  unfold UnitaryLifts.Lift
  rw [← small]
  exact ext _ (all hg)

end
end Theory.FaceGeneration
