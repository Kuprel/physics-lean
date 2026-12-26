import math.QuantumFaces
import math.OmitOutcome

/-!
# The matrix of a complete, perfectly distinguishing measurement

Choose one unit vector from the range of each of the given preparations.
The corresponding effect fixes that vector and all other effects kill it.
Hermiticity makes the vectors orthogonal. With as many answers as levels
they are a basis, so even a general measurement has the required form.
-/

namespace Theory.PerfectReadout
open Matrix Universal StateAutomorphisms StateEffects KadisonWigner QuantumOperations
open ManyBitPauli
open scoped ComplexOrder
noncomputable section

variable {N : ℕ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ

theorem unit_column {X : M} (hx : X ∈ densities (Fin N)) :
    ∃ v, star (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 1 := by
  obtain ⟨u,hu⟩ : ∃ u, X *ᵥ u ≠ 0 := by
    by_contra! h
    have he : X = 0 := Matrix.ext_iff_mulVec.mpr fun v => (h v).trans (zero_mulVec v).symm
    have := hx.2
    simp [he] at this
  let w := X *ᵥ u
  have hp := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hu)
  let r := Real.sqrt (star w ⬝ᵥ w).re
  have hr : 0 < r := Real.sqrt_pos.mpr hp.1
  have e : star w ⬝ᵥ w = ((r*r : ℝ) : ℂ) :=
    Complex.ext (Real.mul_self_sqrt hp.1.le).symm (by simpa using hp.2.symm)
  refine ⟨r⁻¹ • u,?_⟩
  rw [mulVec_smul,star_smul,star_trivial,smul_dotProduct,dotProduct_smul,e]
  simp only [Complex.real_smul,← Complex.ofReal_mul]
  rw [show r⁻¹ * (r⁻¹ * (r*r)) = 1 by field_simp,Complex.ofReal_one]

theorem complete (ρ E : Fin N → M) (hρ : ∀ i, ρ i ∈ densities (Fin N))
    (he : ∀ i, Effect (E i)) (perfect : ∀ i j, odds (E i) (ρ j) = if i = j then 1 else 0) :
    ∃ U : M, Uᴴ * U = 1 ∧ ∀ i, E i = conjN U (basisP i) := by
  have tr (i j) : (ρ j * E i).trace = if i = j then 1 else 0 := by
    rw [trace_mul_comm,← trace_real (he i).1.isHermitian (hρ j).1.isHermitian]
    change ((odds (E i) (ρ j) : ℝ) : ℂ) = _
    rw [perfect]
    split <;> simp
  have yes (i) : E i * ρ i = ρ i := by
    have h := Capacity.mul_eq_zero_of_trace_mul_eq_zero _ _ (hρ i).1 (he i).2
      (by rw [mul_sub,mul_one,trace_sub,(hρ i).2,tr,ite_eq_left rfl,sub_self])
    rw [sub_mul,one_mul,sub_eq_zero] at h
    exact h.symm
  have no (i j) (h : i ≠ j) : E i * ρ j = 0 :=
    Capacity.mul_eq_zero_of_trace_mul_eq_zero _ _ (hρ j).1 (he i).1 (by rw [tr,ite_eq_right h])
  choose u hu using fun i => unit_column (hρ i)
  let v := fun i => ρ i *ᵥ u i
  have on (i) : E i *ᵥ v i = v i := by unfold v; rw [mulVec_mulVec,yes]
  have off (i j) (h : i ≠ j) : E i *ᵥ v j = 0 := by unfold v; rw [mulVec_mulVec,no i j h,zero_mulVec]
  have ortho (i j) : star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    split
    · subst j; exact hu i
    · rename_i h
      rw [← on i,star_mulVec,(he i).1.isHermitian.eq,← dotProduct_mulVec,off i j h,dotProduct_zero]
  let U : M := Matrix.of fun i j => v j i
  have unit : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact ortho i j
  refine ⟨U,unit,fun i => ?_⟩
  have a : E i * U = U * basisP i := by
    ext k j
    rw [basisP_eq]
    have b : (E i * U) k j = (E i *ᵥ v j) k := rfl
    rw [b]
    by_cases h : i = j
    · subst j; rw [on]; simp [Matrix.mul_apply,single_apply,U]
    · rw [off _ _ h]; simp [Matrix.mul_apply,h]
  rw [conjN_apply,← a,Matrix.mul_assoc,mul_eq_one_comm.mp unit,mul_one]

theorem measurement (x : Fin N → Space N) (p : Fin N → Module.Dual ℝ (Space N))
    (hx : ∀ i, x i ∈ (family N).states) (hp : ∀ i, p i ∈ (family N).effects)
    (read : ∀ i j, p i (x j) = if i = j then 1 else 0) :
    ∃ U : M, Uᴴ * U = 1 ∧ ∀ i y, y ∈ (family N).states →
      p i y = (conjN Uᴴ y.val i i).re := by
  choose E he val using fun i => (identifies_chart (Equiv.refl (Fin N))).effect _ (hp i)
  have spec (i y) (hy : y ∈ (family N).states) : p i y = odds (E i) y.val := val i y hy
  obtain ⟨U,hu,eq⟩ := complete (fun i => (x i).val) E hx he
    (fun i j => (spec i _ (hx j)).symm.trans (read i j))
  refine ⟨U,hu,fun i y hy => ?_⟩
  rw [spec _ _ hy,eq]
  change (conjN U (basisP i) * y.val).trace.re = _
  rw [conjN_apply,conjN_apply,conjTranspose_conjTranspose,Matrix.mul_assoc,
    Matrix.mul_assoc,trace_mul_comm U,Matrix.mul_assoc,
    basisP_eq,trace_single_mul,one_smul]

open ModelOperations OmitOutcome UnitaryActions

theorem undo {U : M} (hu : Uᴴ * U = 1) (x : Space N) :
    turn Uᴴ (turn U x) = x := by
  apply Subtype.ext
  change conjN Uᴴ (conjN U x.val) = x.val
  rw [← conjN_mul,hu,conjN_one]

theorem redo {U : M} (hu : Uᴴ * U = 1) (x : Space N) :
    turn U (turn Uᴴ x) = x := by
  simpa only [conjTranspose_conjTranspose] using undo (adj_unitary hu) x

/-- Change the basis of the inclusion, including both directions for
the smaller system's transformations and effects. -/
theorem subsystem {k : ℕ} {U : Matrix (Fin (k+1)) (Fin (k+1)) ℂ} (hu : Uᴴ * U = 1)
    (p : Module.Dual ℝ (Space (k+1))) (hp : ∀ y ∈ (family (k+1)).states,
      p y = (conjN Uᴴ y.val 0 0).re) :
    ∃ j, Subsystem (family k) (family (k+1)) p j := by
  let R := family (k+1)
  let D := family k
  let A := turn U
  let B := turn Uᴴ
  have a : A ∈ R.changes := ⟨_,hu,rfl⟩
  have b : B ∈ R.changes := ⟨_,adj_unitary hu,rfl⟩
  have ba (x) : B (A x) = x := undo hu x
  have ab (x) : A (B x) = x := redo hu x
  let d := Equiv.refl (Fin (k+1))
  obtain ⟨j,hj⟩ := QuantumFaces.face d (keep d)
  let J := A.comp j
  have image : ⇑J '' D.states = ⇑A '' (⇑j '' D.states) := Set.image_comp A j _
  have back : ⇑B '' (⇑J '' D.states) = ⇑j '' D.states := by
    rw [image,← Set.image_comp,show ⇑B ∘ ⇑A = id from funext ba,Set.image_id]
  have face (y) (hy : y ∈ R.states) :
      B y ∈ ⇑j '' D.states ↔ p y = 0 := by
    have hm := moves R b hy
    unfold D
    rw [hj.face]
    simp only [Set.mem_ofPred_eq,lost,hp _ hy]
    refine ⟨fun h => congrArg Complex.re h.2, fun h => ⟨hm,?_⟩⟩
    have hi := (Complex.nonneg_iff.mp (show (0 : ℂ) ≤ (B y).val 0 0 from
      (show (B y).val.PosSemidef from hm.1).diag_nonneg)).2
    exact Complex.ext h hi.symm
  refine ⟨J,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx y hy h => hj.faithful hx hy ((Function.LeftInverse.injective ba) h)
  · rw [image]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have h := hz
      unfold D at h
      rw [hj.face] at h
      have ht := moves R a h.1
      exact ⟨ht,(face _ ht).mp (by rwa [ba])⟩
    · rintro ⟨hy,e⟩
      exact ⟨B y,(face y hy).mpr e,ab y⟩
  · intro g hg
    obtain ⟨f,hf,e⟩ := hj.extend _ hg
    refine ⟨A * (f * B),R.changes.mul_mem a (R.changes.mul_mem hf b),fun x hx => ?_⟩
    change A (f (B (A (j x)))) = A (j (g x))
    rw [ba,e _ hx]
  · intro f hf h
    have eq : ⇑(B * (f * A)) '' (⇑j '' D.states) = ⇑j '' D.states := by
      change (⇑B ∘ (⇑f ∘ ⇑A)) '' _ = _
      rw [Set.image_comp,Set.image_comp,← image,h,back]
    obtain ⟨g,hg,e⟩ := hj.restrict _ (R.changes.mul_mem b (R.changes.mul_mem hf a)) eq
    refine ⟨g,hg,fun x hx => ?_⟩
    change f (A (j x)) = A (j (g x))
    rw [← e _ hx]
    exact (ab _).symm
  · intro g hg
    obtain ⟨f,hf,e⟩ := hj.extendTest _ hg
    refine ⟨f.comp B,fun _ hy => R.valid _ hf (moves R b hy),fun x hx => ?_⟩
    change f (B (A (j x))) = g x
    rw [ba,e _ hx]
  · intro f hf
    exact hj.restrictTest (f.comp A) (fun _ hy => R.valid _ hf (moves R a hy))

theorem all_measurements : OmitOutcome.FullSubspaces family := by
  intro k _ x p hx hp read _
  obtain ⟨U,hu,h⟩ := measurement x p hx hp read
  exact subsystem hu (p 0) (h 0)

end
end Theory.PerfectReadout
