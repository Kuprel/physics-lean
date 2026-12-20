import math.BMNThreeRegular
import math.BMNThreeSelection

/-!
# The cubic comparison survives scheme changes and higher-loop terms
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Filter Topology FullTrace Set
variable {J n : ℕ} {d : ℝ}

namespace Model

variable (H : Model J)

theorem realizes (hJ : 2 ≤ J) (h : 2*n ≤ J) :
    ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, H.Occurs g (f g)) ∧
      Bethe.Cubic J n f (Bethe.thirdCoeff J n 0) := by
  obtain ⟨C,k⟩ := H.near hJ h
  obtain ⟨s,hs,e⟩ := k.exists_mem
  choose! f hf using e
  have a : Tendsto (fun g => factor J*g) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul (factor J)
  have t : ∀ᶠ g in 𝓝[>] (0:ℝ), factor J*g ∈ s := a.eventually hs
  refine ⟨fun g => f (factor J*g),t.mono fun g u => (hf _ u).1,
    cubic_of_bound (C := C * factor J^4) ?_⟩
  filter_upwards [t,self_mem_nhdsWithin] with g hg gp
  change 0 < g at gp
  have m := (hf _ hg).2
  rw [rescale,abs_mul,abs_of_pos (factor_pos (by omega)),abs_of_pos gp,
    mul_pow,← mul_assoc] at m
  exact m

theorem branches (hJ : 2 ≤ J) : Branches H.Occurs J where
  realize i := H.realizes hJ (within i)
  full g F h q b k := exhaust (M := H.total (factor J*g)) (F := F) (b := b)
    (fun _ p => H.total_even p _) h q k

theorem select (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    Fits H.Occurs J n d ↔ d = 0 :=
  (H.branches (by omega)).fits_iff hn h hd

theorem coefficients (hJ : 2 ≤ J) (h : 2*n ≤ J) {f : ℝ → ℝ}
    (hf : Path H.Occurs J n f) : Bethe.Cubic J n f (Bethe.thirdCoeff J n 0) :=
  (H.branches hJ).any hJ h hf

end Model

def FromDiagrams (J : ℕ) (r t b : ℝ) :=
  ∃ F : PairState (Site J), CyclicPair F ∧ F ≠ 0 ∧
    ∀ x y, x ≠ y →
      t*oneLoop 1 F x y + t^2*twoLoop 1 F x y + t^3*diagrams r 1 F x y = b*F x y

theorem direct_action (hJ : 2 ≤ J) {u : Line J} (hu : EvenLine u) (r t : ℝ)
    (x y : Site J) (h : x ≠ y) :
    t*oneLoop 1 (word u) x y + t^2*twoLoop 1 (word u) x y +
      t^3*diagrams r 1 (word u) x y = word ((truncated J r).total t *ᵥ u) x y := by
  rw [action_words hJ hu _ _ _ h,diagrams_action hJ hu r x y h,
    ← word_scale,← word_add]
  have a : chain J t *ᵥ u + t^3 • ((third J + r • skew J) *ᵥ u) =
      (truncated J r).total t *ᵥ u := by
    simp only [Model.total,Model.regular,Model.cubicMatrix,truncated,chain,
      add_mulVec,smul_mulVec,smul_zero,add_zero]
    module
  rw [a]

theorem direct_iff (hJ : 2 ≤ J) (r t b : ℝ) :
    FromDiagrams J r t b ↔ OnLine ((truncated J r).total t) b := by
  constructor
  · rintro ⟨F,hF,nz,e⟩
    obtain ⟨u,⟨hu,rfl⟩,_⟩ := (representation F).mp hF
    refine ⟨u,fun z => nz (by rw [z,word_zero]),hu,?_⟩
    funext i
    have h := Ne.symm (span_ne (Nat.le_of_lt_succ i.isLt))
    have k := e 0 (spanGap J i.val) h
    rw [direct_action hJ hu _ _ _ _ h,PlaneWave.recover,PlaneWave.recover] at k
    exact k
  rintro ⟨u,hu,p,q⟩
  refine ⟨word u,⟨p.identical,rotate_word u,fun x => by simp [word,translate,cyclic]⟩,
    fun h => hu (faithful (h.trans (word_zero J).symm)),?_⟩
  intro x y hxy
  rw [direct_action hJ p _ _ _ _ hxy,q,word_scale]

theorem schemes (hJ : 2 ≤ J) (r : ℝ) :
    Branches (fun g => FromDiagrams J r (factor J*g)) J := by
  have e : (fun g => FromDiagrams J r (factor J*g)) = (truncated J r).Occurs := by
    funext g b
    exact propext (direct_iff hJ r _ _)
  rw [e]
  exact (truncated J r).branches hJ

theorem superspace (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    Fits (fun g => FromDiagrams J 1 (factor J*g)) J n d ↔ d = 0 :=
  (schemes (by omega : 2 ≤ J) 1).fits_iff hn h hd

end
end Theory.PlaneWave.ThreeLoop
