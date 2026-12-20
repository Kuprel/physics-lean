import math.BMNThreeCoefficients

/-!
# Completeness and uniqueness of the small-coupling energy branches
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Filter Topology FullTrace
variable {J n : ℕ} {f k : ℝ → ℝ}

variable {E : ℝ → ℝ → Prop}

def Path (E : ℝ → ℝ → Prop) (J n : ℕ) (f : ℝ → ℝ) :=
  (∀ᶠ g in 𝓝[>] 0, E g (f g)) ∧
  Tendsto (fun g => f g/g) (𝓝[>] 0) (𝓝 (firstCoeff J n))

abbrev Follows (J n : ℕ) (f : ℝ → ℝ) := Path (Actual J) J n f

structure Branches (E : ℝ → ℝ → Prop) (J : ℕ) : Prop where
  realize : ∀ i : Index J, ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, E g (f g)) ∧
    Bethe.Cubic J i.val f (Bethe.thirdCoeff J i.val 0)
  full : ∀ g (F : Index J → ℝ), (∀ i, E g (F i)) → Function.Injective F →
    ∀ b, E g b → ∃ i, F i = b

theorem finite_branches (hJ : 2 ≤ J) : Branches (Actual J) J where
  realize i := branch hJ (within i)
  full g F a d b e :=
    exhaust (F := F) (b := b) (M := matrix J (factor J*g)) (fun _ h => invariant h _)
      (fun i => (spectrum_iff hJ _ _).mp (a i)) d ((spectrum_iff hJ _ _).mp e)

theorem slope_injective (hJ : 2 ≤ J) :
    Function.Injective (fun i : Index J => firstCoeff J i.val) := by
  have u : StrictMono (fun i : Index J => firstCoeff J i.val) := by
    intro i j h
    dsimp only
    rw [← Comparison.factor_eigen,← Comparison.factor_eigen]
    exact mul_lt_mul_of_pos_left (Comparison.distinct h (within j)) (factor_pos (by omega))
  exact u.injective

theorem apart (hJ : 2 ≤ J) {i j : Index J} (d : i ≠ j)
    (a : Path E J i.val f) (b : Path E J j.val k) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), f g ≠ k g := by
  have u : firstCoeff J i.val - firstCoeff J j.val ≠ 0 :=
    sub_ne_zero.mpr fun e => d (slope_injective hJ e)
  filter_upwards [(a.2.sub b.2).eventually_ne u] with g r e
  exact r (sub_eq_zero.mpr (congrArg (· / g) e))

theorem Branches.all_levels (s : Branches E J) (hJ : 2 ≤ J) {F : Index J → ℝ → ℝ}
    (a : ∀ i, Path E J i.val (F i)) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), Function.Injective (fun i => F i g) ∧
      ∀ b, E g b ↔ ∃ i, F i g = b := by
  have d : ∀ᶠ g in 𝓝[>] (0:ℝ), Function.Injective (fun i => F i g) := by
    simp only [Function.Injective,eventually_all]
    intro i j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    exact (apart hJ e (a i) (a j)).mono fun _ ne he => (ne he).elim
  filter_upwards [d,eventually_all.mpr fun i => (a i).1] with g inj hg
  refine ⟨inj,fun b => ⟨fun hb => ?_,?_⟩⟩
  · exact s.full g _ hg inj b hb
  rintro ⟨i,rfl⟩
  exact hg i

theorem Branches.unique (s : Branches E J) (hJ : 2 ≤ J) (h : 2*n ≤ J)
    (hf : Path E J n f) (hk : Path E J n k) :
    f =ᶠ[𝓝[>] 0] k := by
  choose F lev cf using s.realize
  have a (i : Index J) : Path E J i.val (F i) := ⟨lev i,(cf i).1.1⟩
  let j : Index J := ⟨n,by omega⟩
  have match_one {q : ℝ → ℝ} (hq : Path E J n q) : F j =ᶠ[𝓝[>] 0] q := by
    have u : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ i, F i g = q g → i = j := by
      rw [eventually_all]
      intro i
      by_cases e : i = j
      · exact Eventually.of_forall fun _ _ => e
      exact (apart hJ e (a i) hq).mono fun _ ne he => (ne he).elim
    filter_upwards [s.all_levels hJ a,hq.1,u] with g hg b c
    obtain ⟨i,e⟩ := (hg.2 _).mp b
    rwa [← c i e]
  exact (match_one hf).symm.trans (match_one hk)

theorem Branches.any (s : Branches E J) (hJ : 2 ≤ J) (h : 2*n ≤ J) (hf : Path E J n f) :
    Bethe.Cubic J n f (Bethe.thirdCoeff J n 0) := by
  obtain ⟨k,l,t⟩ := s.realize ⟨n,by omega⟩
  have e := s.unique hJ h (f := k) ⟨l,t.1.1⟩ hf
  exact cubic_of_rate (t.2.congr' (e.mono fun g q => by rw [q]))

theorem every_branch (hJ : 2 ≤ J) (h : 2*n ≤ J) (hf : Follows J n f) :
    Bethe.Cubic J n f (Bethe.thirdCoeff J n 0) :=
  (finite_branches hJ).any hJ h hf

end
end Theory.PlaneWave.ThreeLoop
