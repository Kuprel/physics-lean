import math.BMNQuantum

/-!
# The first allowed excited state in the opposite-mode sector
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open FiniteBosons DiagonalEnergy

theorem level_matching {ψ : Waves} {n : ℕ} (hn : 0 < n)
    (p : Eigen (momenta n) ψ 0) {m : Occupation} (hm : ψ m ≠ 0) :
    m = balanced (m false) := by
  have q := supported p hm
  rw [momentum_level] at q
  have l : (m false:ℝ) = m true :=
    sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (by positivity))
  have : m false = m true := by exact_mod_cast l
  funext b
  cases b
  · rfl
  · exact this.symm

theorem balanced_energy (w : ℝ) (a : ℕ) :
    level (weights w) (balanced a) = 2*w*a := by
  simp only [frequency_level,balanced]
  push_cast
  ring

theorem balanced_momentum (n a : ℕ) :
    level (momenta n) (balanced a) = 0 := by
  simp [momentum_level,balanced]

theorem tower (w : ℝ) (n a : ℕ) :
    Eigen (momenta n) (state (balanced a)) 0 ∧
    Eigen (weights w) (state (balanced a)) (2*w*a) := by
  rw [← balanced_momentum n a,← balanced_energy w a]
  exact ⟨state_eigen _ _,state_eigen _ _⟩

theorem all_pairs {ψ : Waves} {w a : ℝ} {n : ℕ} (hn : 0 < n) (hw : 0 < w)
    (h : ψ ≠ 0) (p : Eigen (momenta n) ψ 0) (e : Eigen (weights w) ψ a) :
    ∃ k : ℕ, a = 2*w*k ∧ ψ = (ψ (balanced k)) • state (balanced k) := by
  have present : ∃ m, ψ m ≠ 0 := by
    by_contra! d
    exact h (lp.ext (funext d))
  obtain ⟨m,hm⟩ := present
  have key (j : Occupation) (hj : ψ j ≠ 0) : a = 2*w*j false := by
    rw [← supported e hj]
    exact (congrArg (level (weights w)) (level_matching hn p hj)).trans
      (balanced_energy _ _)
  refine ⟨m false,key m hm,?_⟩
  apply lp.ext
  funext i
  rw [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = balanced (m false)
  · simp [hi,state,ket]
  have z : ψ i = 0 := by
    by_contra hz
    have r : (i false:ℝ) = m false := mul_left_cancel₀ (by positivity : 2*w ≠ 0)
      ((key i hz).symm.trans (key m hm))
    have q : i false = m false := by exact_mod_cast r
    exact hi ((level_matching hn p hz).trans (congrArg balanced q))
  simp [state,ket,lp.single_apply,hi,z]

def allowed (w : ℝ) (n : ℕ) : Set ℝ :=
  {a | 0 < a ∧ ∃ ψ : Waves, ψ ≠ 0 ∧ Eigen (momenta n) ψ 0 ∧ Eigen (weights w) ψ a}

theorem first_pair {w : ℝ} {n : ℕ} (hn : 0 < n) (hw : 0 < w) :
    IsLeast (allowed w n) (2*w) := by
  constructor
  · have q := tower w n 1
    rw [Nat.cast_one,mul_one] at q
    refine ⟨by positivity,state (balanced 1),?_,q⟩
    exact norm_ne_zero_iff.mp (by rw [state_norm]; norm_num)
  · rintro a ⟨ha,ψ,hψ,p,e⟩
    obtain ⟨k,rfl,_⟩ := all_pairs hn hw hψ p e
    have hk : 1 ≤ k := by
      by_contra! hk
      have : k = 0 := by omega
      simp [this] at ha
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk)

def bulkEnergy (g : ℝ) (n : ℕ) := 2 * frequency g n

theorem from_action {g w : ℝ} {n : ℕ} (hn : 0 < n) (hg : 0 ≤ g) (hw : 0 < w)
    (h : Stationary g (travel w n)) (k : Stationary g (travel w (-(n:ℤ)))) :
    IsLeast (allowed w n) (bulkEnergy g n) := by
  have e := (both_directions hg hw n).mp ⟨h,k⟩
  rw [bulkEnergy,← e]
  exact first_pair hn hw

end
end Theory.PlaneWave
