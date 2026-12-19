import math.FaceGeneration
import math.RayFactorization

/-!
# Generating every unitary from two omissions

One face and a single exchange of its omitted ray with a retained
ray suffice. Products supply every ray permutation and the required
inverses, even when the phases in the lifts are arbitrary. A second
face can provide the exchange. Diagonal corrections then give all
three factors of an arbitrary unitary.
-/
namespace Theory.TwoOmissions
noncomputable section
open Matrix QuantumOperations ModelOperations KadisonWigner UnitaryActions
open PhasePairs RayPermutations BlockGeneration FaceGeneration
open scoped ComplexOrder

variable {n : ℕ} {O : Operations (Space n)}
  {W S T : Matrix (Fin n) (Fin n) ℂ} {i j k : Fin n}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The exchanges within one face, together with a single exchange
crossing its boundary, generate every ray exchange. -/
theorem exchanges_of_swap (hw : Wᴴ * W = 1) (ne : i ≠ j) (a : OnFace O W i)
    (s : Moves S (Equiv.swap i j)) (allow : allows O W S) : Exchanges O W := by
  have reach (x : Fin n) (hx : i ≠ x) :
      ∃ A : M, Moves A (Equiv.swap x i) ∧ allows O W A := by
    obtain ⟨V,v,hv⟩ := a.exchange ne hx
    have e := (v.mul s).mul v
    rw [Equiv.swap_mul_swap_mul_swap ne hx] at e
    exact ⟨_,e,(hv.mul allow hw).mul hv hw⟩
  intro x y h
  by_cases ix : i = x
  · subst x
    rw [Equiv.swap_comm]
    exact reach y h
  by_cases iy : i = y
  · subst y
    exact reach x ix
  exact a.exchange ix iy

/-- Conjugate one available face by a reversible unitary moving
its missing ray. The unitary need not permute the other rays. -/
theorem move (hw : Wᴴ * W = 1) (face : OnFace O W i)
    (s : Sᴴ * S = 1) (h : conjN S (basisP i) = basisP j)
    (go : allows O W S) (back : allows O W Sᴴ) : OnFace O W j := by
  intro T t fix
  have q := conjugate (adj_unitary s) t
  have keep : conjN (conjN Sᴴ T) (basisP i) = basisP i := by
    rw [conjN_apply Sᴴ T,conjTranspose_conjTranspose,conjN_mul,conjN_mul,h,fix,
      ← h,← conjN_mul,s,conjN_one]
  obtain ⟨V,v,hv,e⟩ := face _ q keep
  refine ⟨conjN S V,conjugate s v,?_,?_⟩
  · rw [conjN_apply]
    exact (go.mul hv hw).mul back hw
  intro X hx off
  have eq := e (conjN Sᴴ X) (conj_mem (adj_unitary s) hx) ((coordinate s h X).trans off)
  rw [conjN_apply S V,conjN_mul,conjN_mul,eq,conjN_apply Sᴴ T,conjTranspose_conjTranspose,
    conjN_mul,conjN_mul,← conjN_mul S Sᴴ,← conjN_mul S Sᴴ,mul_eq_one_comm.mp s,
    conjN_one,conjN_one]

theorem all_faces (hn : 3 ≤ n) (hw : Wᴴ * W = 1)
    (a : OnFace O W i) (swaps : Exchanges O W) : OnFaces O W := by
  intro k
  by_cases same : i = k
  · exact same ▸ a
  obtain ⟨U,u,hu⟩ := swaps i k same
  exact move hw a u.unitary (by rw [u.ray,Equiv.swap_apply_left]) hu
    (swaps.inverse (by omega) hw u hu)

/-- Once diagonal gates are available, the action of a lift can be
corrected on the omitted ray. No assumption on its phase is needed. -/
theorem exact_gate (hn : 3 ≤ n) (hw : Wᴴ * W = 1) (faces : OnFaces O W)
    (ht : Tᴴ * T = 1) (fix : conjN T (basisP k) = basisP k) : allows O W T := by
  obtain ⟨A,a,ha,eq⟩ := faces k _ ht fix
  have m : Moves (Aᴴ * T) 1 := by
    refine ⟨unitary_mul (adj_unitary a) ht,fun l => ?_⟩
    rw [conjN_mul,← same_rays a ht eq l,← conjN_mul,a,conjN_one,Equiv.Perm.one_apply]
  obtain ⟨d,hd,h⟩ := m.diagonal_form
  have pairs : AtBasis O W := fun _ _ ne => faces.pairs hn hw ne
  have gate := ha.mul (pairs.diagonals (by omega) hw hd) hw
  rwa [← h,← Matrix.mul_assoc,mul_eq_one_comm.mp a,one_mul] at gate

/-- Given one face, it is necessary and sufficient to exchange the
omitted ray with any one other ray, allowing unknown phases. -/
theorem all_iff_swap (hn : 3 ≤ n) (hw : Wᴴ * W = 1) (a : OnFace O W i) :
    (family n).changes ≤ O.changes ↔
      ∃ j, i ≠ j ∧ ∃ S : M, Moves S (Equiv.swap i j) ∧ allows O W S := by
  constructor
  · intro full
    obtain ⟨j,hj,_⟩ := third hn i i
    have m := permutation (Equiv.swap i j)
    exact ⟨j,hj.symm,_,m,full ⟨_,conjugate hw m.unitary,rfl⟩⟩
  rintro ⟨j,ne,S,s,allow⟩
  obtain ⟨k,ki,kj⟩ := third hn i j
  have faces := all_faces hn hw a (exchanges_of_swap hw ne a s allow)
  rintro _ ⟨U,u,rfl⟩
  obtain ⟨A,B,C,s,t,v,p,q,r,h⟩ := RayFactorization.factor ne ki kj (conjugate (adj_unitary hw) u)
  have gate := ((exact_gate hn hw faces s p).mul (exact_gate hn hw faces t q) hw).mul
    (exact_gate hn hw faces v r) hw
  unfold allows at gate
  rwa [← h,← conjN_mul,mul_eq_one_comm.mp hw,conjN_one] at gate

/-- With all face actions available on the first face, extension of
one particular gate through the second chart is equivalent to having
every unitary conjugation. The gate can be chosen before the ambient
controls are specified. -/
theorem generate {k : ℕ} (hk : 2 ≤ k)
    {B : Matrix (Fin (k+1)) (Fin (k+1)) ℂ} (hb : Bᴴ * B = 1)
    {i j : Fin (k+1)} (ne : i ≠ j)
    {f : Space k →ₗ[ℝ] Space (k+1)} (inc : MatrixInclusions.Inclusion f)
    (im : ⇑f '' (family k).states = face B j) :
    ∃ g ∈ (family k).changes, ∀ R : Operations (Space (k+1)),
      R.states = (family (k+1)).states → OnFace R B i →
        ((family (k+1)).changes ≤ R.changes ↔ UnitaryLifts.Lift R f g) := by
  obtain ⟨l,li,lj⟩ := third (by omega) i j
  have p := permutation (Equiv.swap i l)
  have fix := (p.ray j).trans (by rw [Equiv.swap_apply_of_ne_of_ne ne.symm lj.symm])
  obtain ⟨g,hg,get⟩ := request hb inc im p.unitary fix
  refine ⟨_,hg,fun R large first => ⟨?_,?_⟩⟩
  · intro full
    obtain ⟨V,v,h⟩ := inc.extend (Nat.le_succ k) g hg
    exact ⟨V,full v,h⟩
  intro test
  obtain ⟨A,a,allow,eq⟩ := get R large test
  exact (all_iff_swap (by omega) hb first).mpr
    ⟨l,li.symm,A,⟨a,fun r => (same_rays a p.unitary eq r).trans (p.ray r)⟩,allow⟩

end
end Theory.TwoOmissions
