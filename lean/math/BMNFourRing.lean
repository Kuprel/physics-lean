import math.BMNFourBulk
import math.BMNFourBranch

/-!
# Exact correspondence between cyclic five-site sums and gap matrices
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop
variable {J : ℕ}

def operator (J : ℕ) (β δ : ℝ) := fourthPower J + contacts J β δ

theorem operator_even {u : Line J} (hu : EvenLine u) (β δ : ℝ) :
    EvenLine (operator J β δ *ᵥ u) := by
  simp only [operator,add_mulVec,fourthPower,smul_mulVec,← mulVec_mulVec]
  exact ((first_even (first_even (first_even (first_even hu)))).smul _).add
    (contacts_even _ _ _)

theorem action (hJ : 3 ≤ J) {u : Line J} (hu : EvenLine u) (β δ : ℝ)
    (x y : Site J) (h : x ≠ y) :
    circuit β δ 1 (word u) x y = word (operator J β δ *ᵥ u) x y := by
  obtain ⟨p,hp,q⟩ := gap_exists (sub_ne_zero.mpr (Ne.symm h))
  rw [sides hJ hu hp _ _ q,side_eq hJ hu hp,side_eq hJ hu (Nat.sub_le J p),
    word,translate,q,at_span _ hp,operator,add_mulVec,read_add,
    contacts_read hJ hu hp,← long_action hJ hu hp,add_add_add_comm]

def model (J : ℕ) (β δ : ℝ) : Model J where
  scheme := 0
  higher := fun _ => operator J β δ
  cont := continuous_const
  keep := fun _ _ hu => operator_even hu _ _

def Spectrum (J : ℕ) (β δ t b : ℝ) :=
  ∃ F : PairState (Site J), CyclicPair F ∧ F ≠ 0 ∧
    ∀ x y, x ≠ y → t*oneLoop 1 F x y + t^2*twoLoop 1 F x y +
      t^3*diagrams 0 1 F x y + t^4*circuit β δ 1 F x y = b*F x y

theorem word_action (hJ : 3 ≤ J) {u : Line J} (hu : EvenLine u) (β δ t : ℝ)
    (x y : Site J) (h : x ≠ y) :
    t*oneLoop 1 (word u) x y + t^2*twoLoop 1 (word u) x y +
    t^3*diagrams 0 1 (word u) x y + t^4*circuit β δ 1 (word u) x y =
    word ((model J β δ).total t *ᵥ u) x y := by
  rw [direct_action (by omega : 2 ≤ J) hu _ _ _ _ h,action hJ hu _ _ x y h,
    ← word_scale,← word_add]
  congr 3
  simp only [Model.total,Model.regular,Model.cubicMatrix,truncated,model,
    add_mulVec,smul_mulVec,smul_zero,add_zero,zero_smul]
  module

theorem spectrum_iff (hJ : 3 ≤ J) (β δ t b : ℝ) :
    Spectrum J β δ t b ↔ OnLine ((model J β δ).total t) b := by
  constructor
  · rintro ⟨F,hF,nz,e⟩
    obtain ⟨u,⟨hu,rfl⟩,_⟩ := (representation F).mp hF
    refine ⟨u,fun z => nz (by rw [z,word_zero]),hu,?_⟩
    funext i
    have h := Ne.symm (span_ne (Nat.le_of_lt_succ i.isLt))
    have k := e 0 (spanGap J i.val) h
    rw [word_action hJ hu _ _ _ _ _ h,recover,recover] at k
    exact k
  rintro ⟨u,hu,p,q⟩
  refine ⟨word u,⟨p.identical,rotate_word u,fun x => by simp [word,translate,cyclic]⟩,
    fun h => hu (faithful (h.trans (word_zero J).symm)),?_⟩
  intro x y hxy
  rw [word_action hJ p _ _ _ _ _ hxy,q,word_scale]

def Level (J : ℕ) (β δ g e : ℝ) := Spectrum J β δ (factor J*g) e

theorem level_eq (hJ : 3 ≤ J) (β δ : ℝ) :
    Level J β δ = (model J β δ).Occurs := by
  funext g b
  exact propext (spectrum_iff hJ _ _ _ _)

theorem branches (hJ : 3 ≤ J) (β δ : ℝ) : Branches (Level J β δ) J := by
  rw [level_eq hJ]
  exact (model J β δ).branches (by omega)

end
end Theory.PlaneWave.FourLoop
