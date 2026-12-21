import math.QuadraticRotations

/-!
# Continuous families of driven bilocal words

Parameters may vary in any topological space. No topology is required on the label set. Motion of a leg needs only
be continuous after applying the one-particle map. All fixed-length
words then vary continuously in Hilbert space norm.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies SingletLoops SingletClusters WordOperators
open SingletMinor (Slots)
open scoped InnerProductSpace ComplexConjugate

variable {H I K Λ T : Type} [TopologicalSpace T] {k : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {x : I → H} {f : Prep I → K} (m : Model t x f)

include m in
theorem word_inner {p q : T → Slots k → I}
    (u : ∀ i, Continuous fun s => x (p s i)) (v : ∀ i, Continuous fun s => x (q s i)) :
    Continuous (fun s => ⟪f ⟨k,p s⟩,f ⟨k,q s⟩⟫_ℂ) := by
  simp only [m.realizes.same,kernel,series,value,propagator,Function.comp_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => ?_))
  exact (u i).inner (v (e i))

include m in
theorem words {p : T → Slots k → I} (u : ∀ i, Continuous fun s => x (p s i)) :
    Continuous (fun s => f ⟨k,p s⟩) := by
  rw [continuous_iff_continuousAt]
  intro r
  have b : ∀ i, Continuous fun _ : T => x (p r i) := fun _ => continuous_const
  have c : Continuous fun s => dist (f ⟨k,p s⟩) (f ⟨k,p r⟩) := by
    simp only [dist_eq_norm,norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_sub_left,inner_sub_right]
    exact (Complex.continuous_re.comp (((word_inner m u u).sub (word_inner m
      (p := fun _ => p r) b u)).sub ((word_inner m (q := fun _ => p r) u b).sub
      (continuous_const (y := ⟪f ⟨k,p r⟩,f ⟨k,p r⟩⟫_ℂ))))).sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa using c.tendsto r

variable {z : T → Fin 2 → I}

include m in
theorem create_cont (u : ∀ i, Continuous fun s => x (z s i)) (p : Prep I) :
    Continuous (fun s => create (z s) f p) := by
  apply words m
  rintro ⟨i,j⟩
  cases i using Fin.cases with
  | zero => exact u j
  | succ l => exact continuous_const (y := x (p.2 (l,j))) (X := T)

theorem destroy_cont (u : ∀ i, Continuous fun s => x (z s i)) (p : Prep I) :
    Continuous (fun s => annihilate t x (z s) f p) := by
  obtain ⟨(_|l),p⟩ := p
  · simp only [annihilate]
    exact continuous_const
  simp only [annihilate,erasePair,closeValue,tieValue,tip,Function.comp_apply]
  have c (i : Fin 2) (j : I) : Continuous (fun s => ⟪x (z s i),x j⟫_ℂ) :=
    (u i).inner continuous_const
  exact continuous_finsetSum _ fun _ _ =>
    ((continuous_const.mul ((c _ _).mul (c _ _))).smul continuous_const).add
      (continuous_finsetSum _ fun _ _ =>
        (continuous_const.mul ((c _ _).mul (c _ _))).smul continuous_const)

variable [Fintype Λ] {Z : T → Λ → Fin 2 → I} {a : T → Λ → ℂ}

include m in
theorem continuous_insertions (u : ∀ j i, Continuous fun s => x (Z s j i))
    (v : ∀ j, Continuous fun s => a s j) (p : Prep I) :
    Continuous (fun s => insertions (Z s) (a s) t x f p) :=
  continuous_finsetSum _ fun j _ => ((v j).smul (create_cont m (z := fun s => Z s j) (u j) p)).add
    ((Complex.continuous_conj.comp (v j)).smul
      (destroy_cont (z := fun s => Z s j) (u j) p))

end
end Theory.QuadraticWords
