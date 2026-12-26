import CheckWallSector

/-!
# Exact optimum for two linked wall predictions

After a change of variables, both scores test the same detector.
Their average is the score of the averaged target. Integrating over
the complementary links yields an attaining continuous detector.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace SideMirror
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

def retained (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :=
  wallVariance (productLaw l ν) (density (action g l β)) (density_pos _) Aᶜ f +
    ‖∫ U, f U ∂wilsonLaw g l β ν‖^2

theorem retained_best (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :
    IsGreatest {s : ℝ | ∃ a, Reads A a ∧ score (wilsonLaw g l β ν) f a = s}
      (retained ν β A f) := by
  let μ := productLaw l ν
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  let D := density (action g l β)
  let p : ∀ U, 0 < D U := density_pos _
  let R := resample μ D p Aᶜ
  have diff (a : C(Configuration g l,ℂ)) (w : Reads A a) :
      fitError μ p Aᶜ f a = retained ν β A f - score (wilsonLaw g l β ν) f a := by
    rw [retained,law_eq]
    exact fitError_eq μ p f (by simpa only [compl_compl,Reads] using w)
  constructor
  · let a : C(Configuration g l,ℂ) :=
      ⟨fun U => ⟨R (realPart f) U,R (imagPart f) U⟩,
        Complex.equivRealProdCLM.symm.continuous.comp
          ((R (realPart f)).continuous.prodMk (R (imagPart f)).continuous)⟩
    have w : Reads A a := by
      intro U V h
      have j : EqOn U V Aᶜᶜ := by simpa only [compl_compl] using h
      exact Complex.ext (resample_outside μ D p Aᶜ (realPart f) U V j)
        (resample_outside μ D p Aᶜ (imagPart f) U V j)
    refine ⟨a,w,?_⟩
    have z : fitError μ p Aᶜ f a = 0 := by
      change mean μ D ((R (realPart f) - R (realPart f)) * (R (realPart f) - R (realPart f))) +
        mean μ D ((R (imagPart f) - R (imagPart f)) * (R (imagPart f) - R (imagPart f))) = 0
      simp
    exact (sub_eq_zero.mp ((diff a w).symm.trans z)).symm
  · rintro _ ⟨a,w,rfl⟩
    have u := fitError_nonneg μ p Aᶜ f a
    rw [diff a w] at u
    exact sub_nonneg.mp u

variable (σ : Equiv.Perm Axis) (z : Site l)

def folded (f j : C(Configuration g l,ℂ)) :=
  ((1:ℝ)/2) • (f.comp (restore σ z g) + (j.comp (restore σ z g)).comp (reversal g l))

theorem moment_map {μ : Measure (Configuration g l)}
    (P : C(Configuration g l,Configuration g l)) (h : MeasurePreserving P μ μ)
    (f a : C(Configuration g l,ℂ)) :
    moment μ (f.comp P) (a.comp P) = moment μ f a := by
  have c := f.continuous.mul a.continuous.star
  have v := integral_map (μ:=μ) h.measurable.aemeasurable c.aestronglyMeasurable
  rw [h.map_eq] at v
  exact congrArg Complex.re v.symm

private theorem score_map {μ : Measure (Configuration g l)}
    (P Q : C(Configuration g l,Configuration g l)) (h : MeasurePreserving P μ μ)
    (e : ∀ U, Q (P U) = U) (f a : C(Configuration g l,ℂ)) :
    score μ f (a.comp P) = score μ (f.comp Q) a := by
  have w : (f.comp Q).comp P = f := ContinuousMap.ext fun U => congrArg f (e U)
  have y := moment_map P h (f.comp Q) a
  rw [w] at y
  rw [score,score,y,moment_map P h]

private theorem average_score (μ : Measure (Configuration g l)) [IsFiniteMeasure μ]
    (f j a : C(Configuration g l,ℂ)) :
    score μ f a + score μ j a = 2*score μ (((1:ℝ)/2) • (f+j)) a := by
  have e (b : C(Configuration g l,ℂ)) : moment μ b a =
      reflect μ (ContinuousMap.id _) a b := by
    simp only [moment,reflect,ContinuousMap.id_apply,mul_comm]
  have k : f+j = f - (-1:ℝ) • j := by simp
  simp only [score,e,k,scale_right,sub_right]
  ring

theorem score_fold (f j a : C(Configuration g l,ℂ)) :
    score (wilsonLaw g l β ν) f (a.comp (frame σ g z)) +
      score (wilsonLaw g l β ν) j ((a.comp (reversal g l)).comp (frame σ g z)) =
    2 * score (wilsonLaw g l β ν) (folded σ z f j) a := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]; exact tilt_prob _ _ (density_pos _)
  have k : MeasurePreserving (frame σ g z) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (links_law σ ν β l).comp (shift_law ν z β)
  rw [score_map _ _ k (restore_frame σ z),score_map _ _ k (restore_frame σ z),
    score_map _ (reversal g l) (reversal_law ν l β) twice_links]
  exact average_score _ _ _ _

def sectorScore (T : ℕ) (f j : C(Configuration g l,ℂ)) :=
  retained ν β (sector σ z T) (folded σ z f j)

theorem fits_iff {S c : ℝ} (f j : C(Configuration g l,ℂ)) :
    Fits ν β σ T f j S c ↔ ∃ z : Site l, (1+2*c)*S ≤ 2*sectorScore ν β σ z T f j := by
  constructor
  · rintro ⟨a,b,x,y,⟨z,u,v,rfl,rfl⟩,h⟩
    rw [score_fold] at h
    exact ⟨z,h.trans (mul_le_mul_of_nonneg_left
      ((retained_best ν β (sector σ z T) (folded σ z f j)).2
        ⟨u,(sector_iff σ z u).mpr ⟨v,x,y⟩,rfl⟩) (by norm_num))⟩
  rintro ⟨z,h⟩
  obtain ⟨a,p,w⟩ := (retained_best ν β (sector σ z T) (folded σ z f j)).1
  obtain ⟨v,x,y⟩ := (sector_iff σ z a).mp p
  refine ⟨_,_,x,y,⟨z,a,v,rfl,rfl⟩,?_⟩
  rw [score_fold,w]
  exact h

end SideMirror
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.retained_best
#print axioms WilsonPublicCheck.SideMirror.fits_iff
