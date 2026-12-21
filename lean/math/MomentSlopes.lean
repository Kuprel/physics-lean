import math.MomentDual

/-!
# Supporting slopes give a strictly positive unimodal family
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def OrderedSlopes (s u : ι → ℝ) :=
  ∀ i j k, i < j → j < k →
    (u j-u i)/(s j-s i) ≤ (u k-u j)/(s k-s j)

variable {s u : ι → ℝ}

theorem supporting (p : StrictMono s) (h : OrderedSlopes s u) (i : ι) :
    ∃ v : ℝ, ∀ j, u i + v*(s j-s i) ≤ u j := by
  let L := univ.filter (fun j => j < i)
  let R := univ.filter (fun j => i < j)
  have l : ∃ v : ℝ, (∀ j < i, (u i-u j)/(s i-s j) ≤ v) ∧
      (∀ j > i, v ≤ (u j-u i)/(s j-s i)) := by
    by_cases a : L.Nonempty
    · obtain ⟨k,t,w⟩ := exists_max_image L (fun j => (u i-u j)/(s i-s j)) a
      exact ⟨_,fun j hj => w j (mem_filter.mpr ⟨mem_univ _,hj⟩),
        fun j hj => h k i j (mem_filter.mp t).2 hj⟩
    have b (j) (hj : j < i) : False := a ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    by_cases c : R.Nonempty
    · obtain ⟨k,_,w⟩ := exists_min_image R (fun j => (u j-u i)/(s j-s i)) c
      exact ⟨_,fun j hj => (b j hj).elim,fun j hj => w j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
    exact ⟨0,fun j hj => (b j hj).elim,fun j hj => (c ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim⟩
  obtain ⟨v,a,b⟩ := l
  refine ⟨v,fun j => ?_⟩
  rcases lt_trichotomy j i with t|rfl|t
  · linarith only [(div_le_iff₀ (sub_pos.mpr (p t))).mp (a j t)]
  · simp
  linarith only [(le_div_iff₀ (sub_pos.mpr (p t))).mp (b j t)]

omit [Fintype ι] in
theorem chords (p : StrictMono s) (h : OrderedSlopes s u) {i j k : ι}
    (a : i ≤ j) (b : j ≤ k) (v w : ℝ) (l : u i ≤ v*s i+w) (r : u k ≤ v*s k+w) :
    u j ≤ v*s j+w := by
  rcases a.eq_or_lt with rfl|x
  · exact l
  rcases b.eq_or_lt with rfl|y
  · exact r
  have d := (div_le_div_iff₀ (sub_pos.mpr (p x)) (sub_pos.mpr (p y))).mp (h i j k x y)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (p (x.trans y)))
  linarith only [d,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr (p y).le),
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (p x).le)]

def profile (s u v : ι → ℝ) (i j : ι) :=
  exp (u i + v i*(s j-s i) - u j)

theorem build_profile (p : StrictMono s) (h : OrderedSlopes s u) :
    ∃ v, Peaks (profile s u v) := by
  choose v m using supporting p h
  refine ⟨v,fun _ _ => exp_pos _,fun i j => ?_,?_⟩
  · rw [profile,profile,exp_le_exp]
    simpa only [sub_self,mul_zero,add_zero,sub_nonpos] using m i j
  intro i j k l t x z a b
  by_cases nt : 0 < t
  · rw [profile,← log_le_iff_le_exp nt] at a b ⊢
    have e := chords p h x z (v i) (u i-v i*s i-log t)
      (by linarith only [a]) (by linarith only [b])
    linarith only [e]
  exact (le_of_not_gt nt).trans (exp_pos _).le

end
end Theory.MomentApproximation
