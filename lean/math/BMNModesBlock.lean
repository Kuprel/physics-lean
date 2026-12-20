import math.BMNModesFields

/-!
# Pairwise contributions to the local contractions
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Sphere Finset
open scoped RealInnerProductSpace

abbrev Link := ℤ × ℤ

def scalePair (g : ℝ) (i j : ℤ) := (√(omega g i))⁻¹ * (√(omega g j))⁻¹

def block (g : ℝ) (i j : ℤ) : Data :=
  let r := scalePair g i j
  ⟨r,r*omega g i*omega g j,r*i*j,r*(omega g i*j + i*omega g j)/2⟩

theorem block_symm (g : ℝ) (i j : ℤ) : block g i j = block g j i := by
  simp only [block,scalePair]
  congr 1 <;> ring

theorem scalePair_sq {g : ℝ} (hg : 0 ≤ g) (i j : ℤ) :
    scalePair g i j ^ 2 = 1/(omega g i * omega g j) := by
  rw [scalePair,mul_pow,inv_pow,inv_pow,sq_sqrt (omega_pos hg i).le,
    sq_sqrt (omega_pos hg j).le,one_div,mul_inv]

def synthesis {ι : Type} (S : Finset ι) (a : ι → ℝ) (D : ι → Data) : Data :=
  ⟨∑ i ∈ S, a i*(D i).u,∑ i ∈ S, a i*(D i).v,
    ∑ i ∈ S, a i*(D i).w,∑ i ∈ S, a i*(D i).c⟩

def contrast (p : Packet) (g t σ : ℝ) (q : Link) :=
  angleAt p g t σ q.2 - angleAt p g t σ q.1

def interference (p : Packet) (g t σ : ℝ) (q : Link) :=
  p.amplitude q.1 * p.amplitude q.2 * cos (contrast p g t σ q)

theorem combine (S : Band) (p : Packet) (g t σ : ℝ) :
    alongString S p g t σ =
      synthesis (S ×ˢ S) (interference p g t σ) (fun q => block g q.1 q.2) := by
  have e (x y : Transverse) : ⟪x,y⟫ = (⟪x,y⟫+⟪y,x⟫)/2 := by
    rw [real_inner_comm y x]
    ring
  unfold alongString data
  rw [e (speed S p g t σ) (change S p g t σ)]
  simp only [← real_inner_self_eq_norm_sq,position,speed,change,inner_sum,sum_inner,
    real_inner_smul_left,real_inner_smul_right,radial_dot,along_dot,synthesis,
    Finset.sum_product,← Finset.sum_add_distrib,Finset.sum_div,interference,contrast,
    block,scalePair,amplitude]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    rw [← cos_neg,neg_sub] <;> ring

end
end Theory.PlaneWave.Modes
