import CheckSideMirror

/-!
# Half of the two attainable scores

The time reflection form gives the squared lengths S of the two
targets. Reflection across a second plane ensures a nonnegative inner
product for the two wall predictors. If their scores average more than
half of S, the target vectors cannot be almost opposite.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected.EuclideanData
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace SideMirror
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
variable {a b f j : C(Configuration g l,ℂ)} {S c : ℝ}

omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem wall_rp (h : l.val = 2*T) (u : OnWalls T a) (f : C(Configuration g l,ℂ)) :
    moment (wilsonLaw g l β ν) f a = rp ν β a f := by
  unfold moment rp reflect
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  have e : a (reversal g l U) = a U := u _ _ (fixed_walls h U)
  dsimp only
  rw [e,mul_comm]

theorem in_half (u : OnWalls T a) : InSlab T a :=
  fun _ _ k => u _ _ (k.mono subset_union_right)

theorem in_scale (u : InSlab T a) (r : ℝ) : InSlab T (r • a) :=
  fun _ _ k => congrArg (r • ·) (u _ _ k)

theorem in_sum (u : InSlab T a) (v : InSlab T b) : InSlab T (a+b) :=
  fun _ _ k => congrArg₂ (· + ·) (u _ _ k) (v _ _ k)

theorem scalar_choice {x y A B C S K c : ℝ} (p : 0 < c) (e : c ≤ 1)
    (t : 0 ≤ C) (v : 0 ≤ S + K)
    (u : 0 ≤ 4*(A+B-2*C) - 4*(1+c)*x + (1+c)^2*(2*S-2*K))
    (w : 0 ≤ 4*c^2*(A+B+2*C) - 4*c*(1+c)*y + (1+c)^2*(2*S+2*K))
    (m : (1+2*c)*S ≤ x+y-A-B) :
    2*S - 2*K ≤ (4-4*c^2)*S := by
  have l : 4*c*(1+2*c)*S ≤ (1+c)*(2*S-2*K)*c + (1+c)*(2*S+2*K) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+c by positivity)
    linarith only [mul_nonneg p.le u,w,
      mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr e)) t,
      mul_le_mul_of_nonneg_left m (show 0 ≤ 4*c*(1+c) by positivity)]
  linarith only [l,mul_nonneg (sq_nonneg c) v]

set_option maxHeartbeats 800000 in
theorem score_bound (h : l.val = 2*T)
    (x : InSlab T f) (y : InSlab T j)
    (u : OnWalls T a) (v : OnWalls T b)
    (d : rp ν β f f = S) (k : rp ν β j j = S)
    (p : 0 < c) (e : c ≤ 1) (r : 0 ≤ moment (wilsonLaw g l β ν) a b)
    (m : (1+2*c)*S ≤ score (wilsonLaw g l β ν) f a + score (wilsonLaw g l β ν) j b) :
    rp ν β (f-j) (f-j) ≤ (4-4*c^2)*S := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]; exact tilt_prob _ _ (density_pos _)
  let P := rp ν β (l:=l)
  have sym (F H : C(Configuration g l,ℂ)) : P F H = P H F := reflect_swap ν l β F H
  have left (F H U : C(Configuration g l,ℂ)) : P (F-H) U = P F U - P H U :=
    sub_left _ _ _ _ _
  have right (F H U : C(Configuration g l,ℂ)) : P F (H-U) = P F H - P F U :=
    sub_right _ _ _ _ _
  have scaleL (F H : C(Configuration g l,ℂ)) (w : ℝ) : P (w • F) H = w*P F H :=
    scale_left _ _ _ _ _
  have scaleR (F H : C(Configuration g l,ℂ)) (w : ℝ) : P F (w • H) = w*P F H :=
    scale_right _ _ _ _ _
  have plus (F H : C(Configuration g l,ℂ)) : F + H = F - (-1:ℝ) • H := by simp
  have pos {F : C(Configuration g l,ℂ)} (b : InSlab T F) : 0 ≤ P F F :=
    reflection_positive ν β h F b
  have A := in_half u
  have B := in_half v
  have i := pos ((in_scale (A.sub B) 2).sub (in_scale (x.sub y) (1+c)))
  have o := pos ((in_scale (in_sum A B) (2*c)).sub (in_scale (in_sum x y) (1+c)))
  have z := pos (in_sum x y)
  rw [wall_rp ν β h v] at r
  rw [score,score,wall_rp ν β h u,wall_rp ν β h u,wall_rp ν β h v,wall_rp ν β h v] at m
  change P f f = S at d
  change P j j = S at k
  change 0 ≤ P b a at r
  change (1+2*c)*S ≤ 2*P a f - P a a + (2*P b j - P b b) at m
  change P (f-j) (f-j) ≤ _
  rw [plus a b,plus f j] at o
  rw [plus f j] at z
  simp only [left,right,scaleL,scaleR,sym b a,sym f a,sym j a,sym f b,sym j b,
    sym j f,d,k] at i o z r ⊢
  rw [show S-P f j-(P f j-S) = 2*S-2*P f j by ring]
  exact scalar_choice (A:=P a a) (B:=P b b)
    (x:=P a f-P a j-P b f+P b j) (y:=P a f+P a j+P b f+P b j)
    p e r (by linarith only [z]) (by linarith only [i]) (by linarith only [o])
    (by linarith only [m])

/-- The two trial predictors use only the time walls. Their further
spatial support and reflection relation are encoded in Paired. -/
def Fits (σ : Equiv.Perm Axis) (T : ℕ) (f j : C(Configuration g l,ℂ)) (S c : ℝ) : Prop :=
  ∃ a b, OnWalls T a ∧ OnWalls T b ∧ Paired σ T a b ∧
    (1+2*c)*S ≤ score (wilsonLaw g l β ν) f a + score (wilsonLaw g l β ν) j b

theorem fit_bound (h : l.val = 2*T)
    (x : InSlab T f) (y : InSlab T j)
    (d : rp ν β f f = S) (k : rp ν β j j = S)
    (p : 0 < c) (e : c ≤ 1) {σ : Equiv.Perm Axis} (r : Fits ν β σ T f j S c) :
    rp ν β (f-j) (f-j) ≤ (4-4*c^2)*S := by
  obtain ⟨a,b,u,v,w,t⟩ := r
  exact score_bound ν β h x y u v d k p e (paired_nonneg σ ν β h w) t

end SideMirror
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.score_bound
#print axioms WilsonPublicCheck.SideMirror.fit_bound
