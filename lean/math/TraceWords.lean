import math.RelativeLaplacian
import math.TracelessPowers

/-!
# Ordered trace observables at finite rank

For each side separately take multiplication by the centered power of
degree k and its Fock lowering operator. The alphabet is finite, with
two letters for each k from 2 to n. Word length is unrestricted.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock
open scoped InnerProductSpace

abbrev Letter (n : ℕ) := Fin (n-1) × Bool
variable {n : ℕ}

def order (a : Letter n) : ℕ := a.1.val + 2

def flip (a : Letter n) : Letter n := (a.1,!a.2)

def operate {ι : Type} [Fintype ι] (e : ι → ι) (Q : ℕ → Poly ι)
    (a : Letter n) : Module.End ℂ (Poly ι) :=
  if a.2 then LinearMap.mulLeft ℂ (Q (order a)) else lower e (order a) (Q (order a))

theorem operate_pair {ι : Type} [Fintype ι] {e : ι → ι} (he : Function.Involutive e)
    {Q : ℕ → Poly ι} (hq : ∀ k, (Q k).IsHomogeneous k)
    (a : Letter n) (p q : Poly ι) :
    ⟪embed (operate e Q a p), embed q⟫_ℂ =
      ⟪embed p, embed (operate e Q (flip a) q)⟫_ℂ := by
  rcases a with ⟨i,_|_⟩
  · rw [← inner_conj_symm, ← inner_conj_symm (embed p)]
    exact congrArg _ (lower_adjoint he (hq (i.val+2)) q p).symm
  · exact lower_adjoint he (hq (i.val+2)) p q

def matrixWord : List (Letter n) → Poly (Entry n)
  | [] => 1
  | a :: w => operate Prod.swap (matrixPower n) a (matrixWord w)

def particleWord : List (Letter n) → Poly (Fin n)
  | [] => sea n
  | a :: w => operate id (particlePower n) a (particleWord w)

theorem real_power (n k : ℕ) : dagger id (particlePower n k) = particlePower n k := by
  simp [particlePower, mean, dagger_C, dagger_X]

theorem operate_radial (a : Letter n) {f : Poly (Entry n)} (hf : Invariant f) :
    radial (operate Prod.swap (matrixPower n) a f) =
      operate id (particlePower n) a (radial f) := by
  have h : Invariant (matrixPower n (order a)) := (class_center (class_trace n (order a))).invariant
  unfold operate
  split
  · rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, radial_mul, restrict_power]
  · rw [radial_lower h hf, restrict_power]

variable [NeZero n]

theorem operate_relative (a : Letter n) {p : Poly (Fin n)} (hp : p ∈ relative n) :
    operate id (particlePower n) a p ∈ relative n := by
  unfold operate
  split
  · rw [LinearMap.mulLeft_apply, ← restrict_power]
    exact relative_mul (power_mem _) hp
  · rw [lower, LinearMap.smul_apply, real_power, ← restrict_power]
    exact (relative n).smul_mem _ (relative_iter (power_mem _) hp _)

theorem operate_singlet (a : Letter n) {f : Poly (Entry n)} (hf : f ∈ singlets n) :
    operate Prod.swap (matrixPower n) a f ∈ singlets n := by
  have h := singlet_invariant hf
  refine relative_lift ?_ ?_
  · unfold operate
    split
    · exact (singlet_invariant (power_mem _)).mul h
    · rw [lower, LinearMap.smul_apply]
      have g := (iter_radial (singlet_invariant (power_mem (n := n) (order a))).dagger_swap
        h (order a)).1
      intro i j
      rw [map_smul, g i j, smul_zero]
  · rw [operate_radial a h]
    exact operate_relative a (radial_mem hf)

theorem matrixWord_mem (w : List (Letter n)) : matrixWord w ∈ singlets n := by
  induction w with
  | nil => exact (singlets n).one_mem
  | cons a w h => exact operate_singlet a h

theorem particleWord_mem (w : List (Letter n)) : particleWord w ∈ relative n := by
  induction w with
  | nil => exact sea_mem n
  | cons a w h => exact operate_relative a h

theorem word_radial (w : List (Letter n)) : radial (matrixWord w) = particleWord w := by
  induction w with
  | nil => simp [matrixWord, particleWord, radial]
  | cons a w h =>
    rw [matrixWord, particleWord, operate_radial a (singlet_invariant (matrixWord_mem w)), h]

end
end Theory.MatrixOscillator
