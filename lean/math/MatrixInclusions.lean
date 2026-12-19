import math.MatrixSymmetries
import math.MeasurementMixtures

/-!
# Matrix inclusions and orientation

A density matrix supported on a given subspace may be written using
either convention for complex conjugation on the small space. The
description is stable under composition. Even after a sequence of
inclusions, a unitary preserving the final image restricts to a unitary.
An ambient symmetry can also extend the small transpose.
-/
namespace Theory.MatrixInclusions
noncomputable section
open Matrix QuantumOperations QuantumCone RegisterExtension MatrixBasis ModelOperations
open StateAutomorphisms UnitaryActions KadisonWigner LevelFace RegisterLocality
open scoped ComplexOrder

variable {k m n : ℕ}
local notation "V" => Matrix (Fin n) (Fin k) ℂ
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def Inclusion (j : Space k →ₗ[ℝ] Space n) : Prop :=
  ∃ A : V, Aᴴ * A = 1 ∧ ∃ s : Bool, ∀ x, (j x).val = A * orient s x.val * Aᴴ

theorem identity (k : ℕ) : Inclusion (LinearMap.id : Space k →ₗ[ℝ] Space k) :=
  ⟨1,by simp,false,fun x => by simp [orient]⟩

theorem iso_mul {A : V} {B : Matrix (Fin k) (Fin m) ℂ}
    (a : Aᴴ * A = 1) (b : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,a,Matrix.one_mul,b]

theorem bar_adj (A : V) : (Aᴴᵀ)ᴴ = Aᵀ := by ext; simp

theorem iso_bar {A : V} (a : Aᴴ * A = 1) : (Aᴴᵀ)ᴴ * Aᴴᵀ = 1 := by
  rw [bar_adj,← transpose_mul,a,transpose_one]

variable {j : Space k →ₗ[ℝ] Space n}

theorem Inclusion.comp {i : Space m →ₗ[ℝ] Space k} (hj : Inclusion j) (hi : Inclusion i) :
    Inclusion (j ∘ₗ i) := by
  obtain ⟨A,a,s,h⟩ := hj
  obtain ⟨B,b,t,e⟩ := hi
  cases s
  · refine ⟨A * B,iso_mul a b,t,fun x => ?_⟩
    rw [LinearMap.comp_apply,h]
    simp only [orient,Bool.false_eq_true,if_false,e,conjTranspose_mul,Matrix.mul_assoc]
  · refine ⟨A * Bᴴᵀ,iso_mul a (iso_bar b),!t,fun x => ?_⟩
    rw [LinearMap.comp_apply,h]
    cases t <;> simp [orient,e,transpose_mul,conjTranspose_mul,bar_adj,Matrix.mul_assoc]

theorem Inclusion.injective (hj : Inclusion j) : Function.Injective j := by
  obtain ⟨A,a,s,h⟩ := hj
  have back (x) : Aᴴ * (j x).val * A = orient s x.val := by
    rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,a,one_mul,Matrix.mul_assoc,a,mul_one]
  intro x y e
  have b := (back x).symm.trans (by rw [e,back])
  apply Subtype.ext
  cases s <;> simpa [orient] using b

theorem Inclusion.block (hj : Inclusion j) (e : Fin k ↪ Fin n) :
    ∃ U : M, Uᴴ * U = 1 ∧ ∃ s : Bool, ∀ x,
      (j x).val = conjN U (padN e (orient s x.val)) := by
  obtain ⟨A,a,s,h⟩ := hj
  obtain ⟨U,hu,eq⟩ := MeasurementMixtures.complete e a
  refine ⟨U,hu,s,fun x => ?_⟩
  rw [h,← eq,pad_apply,conjN_apply,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The ambient implementation may depend on the chosen subspace,
but it is a single linear change for all preparations. -/
theorem Inclusion.transpose (hj : Inclusion j) (le : k ≤ n) :
    ∃ f ∈ (unrestricted n).changes, ∀ x, f (j x) = j (transposeMap k x) := by
  obtain ⟨U,hu,s,h⟩ := hj.block (Fin.castLEEmb le)
  have un := MatrixSymmetries.maximal (O := family n) rfl
  have a : turn U ∈ (family n).changes := ⟨_,hu,rfl⟩
  have b : turn Uᴴ ∈ (family n).changes := ⟨_,adj_unitary hu,rfl⟩
  refine ⟨turn U * (transposeMap n * turn Uᴴ),
    (unrestricted n).changes.mul_mem (un a)
      ((unrestricted n).changes.mul_mem (transpose_allowed n) (un b)),fun x => Subtype.ext ?_⟩
  change conjN U (conjN Uᴴ (j x).val)ᵀ = (j (transposeMap k x)).val
  rw [h,← conjN_mul Uᴴ,hu,conjN_one,pad_transpose,h]
  cases s <;> rfl

theorem Inclusion.states (hj : Inclusion j) :
    Set.MapsTo j (family k).states (family n).states := by
  obtain ⟨A,a,s,h⟩ := hj
  intro x hx
  have m : orient s x.val ∈ densities (Fin k) := by
    cases s
    · exact hx
    · exact trans_mem hx
  change (j x).val ∈ densities (Fin n)
  rw [h]
  exact ⟨m.1.mul_mul_conjTranspose_same A,by rw [trace_mul_cycle,a,one_mul,m.2]⟩

theorem reorient (s : Bool) (W : M) :
    ∃ V' : M, (Wᴴ * W = 1 → V'ᴴ * V' = 1) ∧
      ∀ X, orient s (conjN W X) = conjN V' (orient s X) := by
  cases s
  · exact ⟨W,id,fun _ => rfl⟩
  · exact ⟨Wᴴᵀ,iso_bar,fun _ => by simp [orient,conjN_apply,transpose_mul,bar_adj,Matrix.mul_assoc]⟩

theorem undo_orient (s : Bool) (X : M) : orient s (orient s X) = X := by
  cases s <;> simp [orient]

theorem Inclusion.extend (hj : Inclusion j) (le : k ≤ n) :
    Extends (family k) (family n) j := by
  let e := Fin.castLEEmb le
  obtain ⟨U,hu,s,h⟩ := hj.block e
  rintro g ⟨W,hw,rfl⟩
  obtain ⟨B,b,r⟩ := reorient s W
  have ext := extend_unitary e (b hw)
  refine ⟨turn (U * (LevelFace.extend e B * Uᴴ)),
    ⟨_,unitary_mul hu (unitary_mul ext (adj_unitary hu)),rfl⟩,fun x _ => Subtype.ext ?_⟩
  change conjN _ (j x).val = (j (turn W x)).val
  rw [h,h,conjN_mul,conjN_mul,← conjN_mul Uᴴ,hu,conjN_one,extend_conj]
  exact congrArg (fun X => conjN U (padN e X)) (r x.val).symm

/-- Compression of an ambient operator needs no choice of coordinates
on the orthogonal complement. -/
theorem Inclusion.compression (hj : Inclusion j) (U : M) :
    ∃ W : Matrix (Fin k) (Fin k) ℂ,
      ∀ x y, turn U (j x) = j y → conjN W x.val = y.val := by
  obtain ⟨A,a,s,h⟩ := hj
  let B := Aᴴ * U * A
  obtain ⟨W,_,r⟩ := reorient s B
  refine ⟨W,fun x y eq => ?_⟩
  have back : Aᴴ * (j y).val * A = orient s y.val := by
    rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,a,one_mul,Matrix.mul_assoc,a,mul_one]
  have e : conjN B (orient s x.val) = orient s y.val := by
    rw [← back,← eq]
    change _ = Aᴴ * conjN U (j x).val * A
    rw [h]
    simp only [B,conjN_apply,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have t := r (orient s x.val)
  rwa [e,undo_orient,undo_orient,eq_comm] at t

/-- Mapping the face into itself suffices for a unitary restriction.
No intermediate face has to be invariant. -/
theorem Inclusion.restrict (hj : Inclusion j) : Restricts (family k) (family n) j := by
  rintro f ⟨U,_,rfl⟩ face
  obtain ⟨W,h⟩ := hj.compression U
  have act (x) (hx : x ∈ (family k).states) :
      turn W x ∈ (family k).states ∧ turn U (j x) = j (turn W x) := by
    obtain ⟨y,hy,eq⟩ := face.subset (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hx))
    have e : turn W x = y := Subtype.ext (h _ _ eq.symm)
    rw [e]
    exact ⟨hy,eq.symm⟩
  have unit : Wᴴ * W = 1 := by
    apply AnyLevels.unitary_of_preserves
    intro X hx
    exact (act ⟨X,hermitian_mem_span hx.1.isHermitian⟩ hx).1
  exact ⟨turn W,⟨_,unit,rfl⟩,fun x hx => (act x hx).2⟩

theorem Inclusion.extends_all (hj : Inclusion j) (le : k ≤ n) :
    Extends (unrestricted k) (unrestricted n) j := by
  intro g hg
  have sub := MatrixSymmetries.maximal (O := family n) rfl
  rcases MatrixSymmetries.forms hg with h|⟨U,hu,rfl⟩
  · obtain ⟨f,hf,act⟩ := hj.extend le _ h
    exact ⟨f,sub hf,act⟩
  obtain ⟨f,hf,act⟩ := hj.extend le (turn U) ⟨_,hu,rfl⟩
  obtain ⟨t,ht,flip⟩ := hj.transpose le
  refine ⟨f * t,(unrestricted n).changes.mul_mem (sub hf) ht,fun x hx => ?_⟩
  rw [Module.End.mul_apply,flip]
  exact act _ (moves (unrestricted k) (transpose_allowed k) hx)

/-- A full ambient symmetry group cannot restrict to smaller controls
that exclude the transpose. -/
theorem Inclusion.restrict_transpose (hj : Inclusion j) (le : k ≤ n)
    {L : Operations (Space k)} {R : Operations (Space n)}
    (states : L.states = (family k).states)
    (all : (unrestricted n).changes ≤ R.changes) (res : Restricts L R j) :
    transposeMap k ∈ L.changes := by
  obtain ⟨f,hf,act⟩ := hj.transpose le
  have face := face_onto (O := family k) (g := transposeMap k)
    (transpose_allowed k) (fun x _ => act x)
  rw [← states] at face
  obtain ⟨g,hg,r⟩ := res f (all hf) face
  rw [states] at r
  have e : g = transposeMap k := LinearMap.ext_on (states_span k) fun x hx =>
    hj.injective ((r x hx).symm.trans (act x))
  exact e ▸ hg

/-- A different linear chart of the same image may reverse the
complex convention on its domain. -/
theorem Inclusion.of_image {i : Space k →ₗ[ℝ] Space n} (hi : Inclusion i)
    (image : ⇑j '' (family k).states = ⇑i '' (family k).states) : Inclusion j := by
  obtain ⟨b,hb,e⟩ := FaceControls.factor (states_span k) hi.injective image
  obtain ⟨s,U,hu,h⟩ := classify b hb
  have std : Inclusion b.toLinearMap := ⟨U,hu,s,h⟩
  rw [show j = i ∘ₗ b.toLinearMap from LinearMap.ext e]
  exact hi.comp std

open OmitOutcome CompleteReadouts

/-- Omit the first ray in any orthonormal basis. -/
theorem orthogonal_image {U : Matrix (Fin (k+1)) (Fin (k+1)) ℂ} (hu : Uᴴ * U = 1) :
    ∃ i : Space k →ₗ[ℝ] Space (k+1), Inclusion i ∧
      ⇑i '' (family k).states =
        {y ∈ (family (k+1)).states | (conjN Uᴴ y.val 0 0).re = 0} := by
  let d := Equiv.refl (Fin (k+1))
  obtain ⟨a,h,model⟩ := QuantumFaces.face_with_chart d (keep d)
  have ha : Inclusion a := ⟨inclusion (keep d),isometry _,false,h⟩
  have hb : Inclusion (turn U) := ⟨U,hu,false,fun _ => rfl⟩
  have spec (y : Space (k+1)) :
      y ∈ ⇑a '' (family k).states ↔ y ∈ (family (k+1)).states ∧ (y.val 0 0).re = 0 := by
    rw [model.face]
    simp only [Set.mem_ofPred_eq,lost]
    refine and_congr_right fun hy => ⟨fun h => congrArg Complex.re h,fun h => ?_⟩
    have hi := (Complex.nonneg_iff.mp (show (0 : ℂ) ≤ y.val 0 0 from
      (show y.val.PosSemidef from hy.1).diag_nonneg)).2
    exact Complex.ext h hi.symm
  refine ⟨_,hb.comp ha,?_⟩
  ext y
  rw [LinearMap.coe_comp,Set.image_comp]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨mem,zero⟩ := (spec _).mp hz
    refine ⟨hb.states mem,?_⟩
    change ((turn Uᴴ (turn U z)).val 0 0).re = 0
    rwa [PerfectReadout.undo hu]
  · rintro ⟨hy,zero⟩
    have back : turn Uᴴ ∈ (family (k+1)).changes := ⟨_,adj_unitary hu,rfl⟩
    exact ⟨turn Uᴴ y,(spec _).mpr ⟨moves _ back hy,zero⟩,PerfectReadout.redo hu y⟩

theorem of_readout (Q : Complete (family (k+1)) (k+1))
    {j : Space k →ₗ[ℝ] Space (k+1)}
    (face : ⇑j '' (family k).states = {y ∈ (family (k+1)).states | Q.p 0 y = 0}) :
    Inclusion j := by
  obtain ⟨U,hu,h⟩ := PerfectReadout.measurement Q.x Q.p Q.state Q.test Q.exact_on
  obtain ⟨i,hi,im⟩ := orthogonal_image hu
  apply hi.of_image
  rw [face,im]
  ext y
  exact and_congr_right fun hy => by rw [h 0 y hy]

end
end Theory.MatrixInclusions
