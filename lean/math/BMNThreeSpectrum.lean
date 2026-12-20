import math.BMNThreeTrial
import math.BMNThreeCoordinates

/-!
# A true cyclic level near the trial energy and an upper bound on the number of levels
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix WithLp
variable {J : ℕ}

def restricted (J : ℕ) (t : ℝ) : Module.End ℝ (physical J) :=
  (toEuclideanLin (matrix J t)).restrict (fun _ hu => invariant hu t)

theorem restricted_symm (J : ℕ) (t : ℝ) : (restricted J t).IsSymmetric :=
  (isSymmetric_toEuclideanLin_iff.mpr (symmetric J t)).restrict_invariant _

theorem level_iff {t b : ℝ} :
    Level J t b ↔ ∃ v, (restricted J t).HasEigenvector b v := by
  constructor
  · rintro ⟨u,hu,p,e⟩
    refine ⟨⟨toLp 2 u,p⟩,Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
    · exact Subtype.ext (congrArg (toLp 2) e)
    · intro z
      exact hu (congrArg (fun x : physical J => x.val.ofLp) z)
  rintro ⟨v,e,z⟩
  refine ⟨v.val.ofLp,?_,v.property,?_⟩
  · exact fun h => z (Subtype.ext (congrArg (toLp 2) h))
  exact congrArg (fun x : physical J => x.val.ofLp) (Module.End.mem_eigenspace_iff.mp e)

theorem certificate (hJ : 2 ≤ J) (n : ℕ) (t : ℝ) (h : wave J n t ≠ 0) :
    ∃ b, Spectrum J t b ∧ |b-forecast J n t| * magnitude (wave J n t) ≤
      |t|^4*magnitude (fourth J n + t • fifth J n) := by
  let u : physical J := ⟨toLp 2 (wave J n t),wave_even J n t⟩
  have hu : u ≠ 0 := fun z => h (congrArg (fun x : physical J => x.val.ofLp) z)
  obtain ⟨b,v,hv,e,r⟩ := spectral_error (restricted_symm J t) hu (forecast J n t)
  refine ⟨b,(spectrum_iff hJ t b).mpr (level_iff.mpr
    ⟨v,Module.End.mem_eigenspace_iff.mpr e,hv⟩),?_⟩
  change |b-forecast J n t| * magnitude (wave J n t) ≤
    ‖toLp 2 (matrix J t *ᵥ wave J n t - forecast J n t • wave J n t)‖ at r
  rw [residual hJ] at r
  change _ ≤ ‖t^4 • toLp 2 (fourth J n + t • fifth J n)‖ at r
  rw [norm_smul,Real.norm_eq_abs,abs_pow] at r
  exact r

open FullTrace

theorem rank_bound (J : ℕ) :
    Module.finrank ℝ (physical J) ≤ Fintype.card (Index J) := by
  let T : physical J →ₗ[ℝ] Coefficients J :=
    (front J).comp ((WithLp.linearEquiv 2 ℝ (Line J)).toLinearMap.comp (physical J).subtype)
  have h : Function.Injective T := by
    intro u v huv
    exact Subtype.ext (congrArg (toLp 2) (front_injective
      (u := u.val.ofLp) (v := v.val.ofLp) u.property v.property huv))
  exact (LinearMap.finrank_le_finrank_of_injective h).trans_eq (Module.finrank_pi ℝ)

theorem exhaust {M : Operator J} (keep : ∀ x, EvenLine x → EvenLine (M *ᵥ x))
    {F : Index J → ℝ}
    (h : ∀ i, OnLine M (F i)) (d : Function.Injective F) {b : ℝ}
    (hb : OnLine M b) : ∃ i, F i = b := by
  by_contra! c
  let f (i : Option (Index J)) := i.elim b F
  have l (i : Option (Index J)) : OnLine M (f i) := by
    cases i with
    | none => exact hb
    | some j => exact h j
  have q : Function.Injective f := by
    intro i j e
    cases i <;> cases j
    · rfl
    · exact (c _ e.symm).elim
    · exact (c _ e).elim
    · exact congrArg some (d e)
  let T : Module.End ℝ (physical J) := (toEuclideanLin M).restrict (fun _ hu => keep _ hu)
  have witness (i : Option (Index J)) : ∃ v, T.HasEigenvector (f i) v := by
    obtain ⟨u,hu,p,e⟩ := l i
    refine ⟨⟨toLp 2 u,p⟩,Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
    · exact Subtype.ext (congrArg (toLp 2) e)
    exact fun z => hu (congrArg (fun x : physical J => x.val.ofLp) z)
  choose v hv using witness
  have r := (T.eigenvectors_linearIndependent' f q v hv).fintype_card_le_finrank
  exact (Nat.not_succ_le_self _) (by simpa only [Fintype.card_option] using r.trans (rank_bound J))

end
end Theory.PlaneWave.ThreeLoop
