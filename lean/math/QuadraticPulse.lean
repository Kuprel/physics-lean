import math.QuadraticPath

/-!
# Compact time profiles and free rotation of the legs

Each current has an independent smooth compact time profile. The
interaction picture moves its two packet labels by the inverse free flow.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordWeights
open PacketFamily (Act Stationary state flow flow_state)
open CompactDrive (Source Covers covered)
open scoped InnerProductSpace

structure Pulse (I : Type) where
  n : ℕ
  legs : Fin n → Fin 2 → I
  profile : Source (Fin n)

variable {I H Λ : Type} [Fintype Λ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x : I → H} {α : Act I}

omit [InnerProductSpace ℂ H] in
theorem compact_size {z : ℝ → Λ → Fin 2 → I} (u : ∀ j i, Continuous fun s => x (z s j i))
    (a : Source Λ) : ∃ C, ∀ s, size (z s) (a.val s) x ≤ C := by
  obtain ⟨R,_,h⟩ := covered a
  have e : Continuous fun s => size (z s) (a.val s) x := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul ((continuous_apply j).comp a.property.1.continuous).norm).mul
      ((u j 0).norm.mul (u j 1).norm)
  obtain ⟨C,b⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn e.continuousOn
  refine ⟨max C 0,fun s => ?_⟩
  by_cases v : R ≤ |s|
  · simp [h s v,size]
  exact (le_abs_self _).trans ((b s (abs_le.mp (not_le.mp v).le)).trans (le_max_left _ _))

variable [CompleteSpace H] (h : Stationary α x)

include h in
theorem moving (i : I) : Continuous fun s => x (α.change (-s) i) := by
  have a : Continuous fun s => ((flow h).U (-s) (state x i)).val :=
    continuous_subtype_val.comp (((flow h).strong (state x i)).comp continuous_neg)
  simp only [flow_state] at a
  exact a

def Pulse.path (J : Pulse I) (h : Stationary α x) : Path x (Fin J.n) where
  legs s j := α.change (-s) ∘ J.legs j
  amplitude := J.profile.val
  continuous_legs j i := moving h (J.legs j i)
  continuous_amplitude j := (continuous_apply j).comp J.profile.property.1.continuous
  bounded := compact_size (z := fun s j => α.change (-s) ∘ J.legs j)
    (fun j i => moving h (J.legs j i)) J.profile

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {f : Prep I → K}

omit [CompleteSpace H] in
theorem dead (z : Λ → Fin 2 → I) (p : Prep I) :
    insertions z 0 t x f p = 0 := by simp [insertions]

theorem Pulse.off (J : Pulse I) {R s : ℝ} (a : Covers J.profile R) (v : R ≤ |s|)
    (p : Prep I) :
    insertions ((J.path h).legs s) ((J.path h).amplitude s) t x f p = 0 := by
  change insertions _ (J.profile.val s) _ _ _ _ = 0
  rw [a s v,dead]

end
end Theory.QuadraticWords
