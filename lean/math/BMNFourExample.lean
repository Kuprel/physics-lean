import math.BMNFourFive

/-!
# Exact five-letter spectrum and a numerical coefficient test
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop Filter Topology

theorem five_spectrum (β δ t b : ℝ) :
    Spectrum 3 β δ t b ↔ b = 0 ∨ b = energy5 β t := by
  rw [spectrum_iff (by decide)]
  constructor
  · rintro ⟨u,nu,hu,e⟩
    by_cases z : b = 0
    · exact Or.inl z
    right
    rw [five_action hu] at e
    have k : u 0-u 1 ≠ 0 := by
      intro q
      rw [q,mul_zero,zero_smul] at e
      exact nu ((smul_eq_zero.mp e.symm).resolve_left z)
    have a := congrFun e 0
    have c := congrFun e 1
    simp [pattern5] at a c
    apply mul_right_cancel₀ k
    linear_combination c-a
  rintro (rfl|rfl)
  · have h : EvenLine (fun _ : Gap 3 => 1) := by
      intro p hp
      rw [read_at _ hp,read_at _ (Nat.sub_le _ _)]
    exact ⟨_,fun z => one_ne_zero (congrFun z 0),h,by rw [five_action h]; simp⟩
  refine ⟨pattern5,fun z => one_ne_zero (congrFun z 0),pattern_even,?_⟩
  rw [five_action pattern_even,show pattern5 0 = 1 from rfl,show pattern5 1 = -1 from rfl]
  module

theorem five_path (β δ : ℝ) :
    Path (Level 3 β δ) 3 1 (fun g => energy5 β (factor 3*g)) := by
  obtain ⟨f,l,m⟩ := (branches (by decide : 3 ≤ 3) β δ).realize ⟨1,by decide⟩
  have a : Path (Level 3 β δ) 3 1 f := ⟨l,m.1.1⟩
  have b : 0 < firstCoeff 3 1 := by
    rw [← Comparison.factor_eigen]
    exact mul_pos (factor_pos (by decide)) (eigen_pos (by decide) (by decide))
  refine ⟨Eventually.of_forall fun g => (five_spectrum β δ _ _).mpr (Or.inr rfl),a.2.congr' ?_⟩
  filter_upwards [a.1,a.2.eventually_ne b.ne'] with g u h
  have k : f g ≠ 0 := fun z => h (by rw [z,zero_div])
  rw [((five_spectrum β δ _ _).mp u).resolve_left k]

theorem five_prediction :
    Tendsto (fun g => ((BES.level 3 1 g - 2) -
      (8*(factor 3*g) - 24*(factor 3*g)^2 + 136*(factor 3*g)^3))/(factor 3*g)^4)
      (𝓝[>] 0) (𝓝 (-920-128*BES.zetaSum 3)) := by
  have a := (match_iff (by decide) (by decide) (by decide) (five_path dressingValue 0)
    (x := BES.root 3 1) (by
      filter_upwards [self_mem_nhdsWithin] with g hg
      exact BES.root_solves (by decide) (by decide) (show 0 < g from hg).le)).mpr rfl
  have v := ((a.neg).div_const (factor 3^4)).const_add (-920-128*BES.zetaSum 3)
  rw [neg_zero,zero_div,add_zero] at v
  have p := factor_pos (show 0 < 3 by decide)
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  rw [energy5,dressingValue,BES.level]
  field_simp
  ring

end
end Theory.PlaneWave.FourLoop
