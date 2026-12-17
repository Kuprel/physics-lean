import FromAxioms.NullCanonicalEnergy
import FromAxioms.ScalarPlaneQNEC

/-!
# Finiteness of the subtracted expectations

Both halves of the right energy are iterated integrals. Verify their
inner and outer integrability separately. The hypotheses refer only
to the point-split stress and a single earlier relative entropy.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open CutEntropy

variable {C : Cut}

def entropy (x : State C.space) (ℏ m : ℝ) (z : ℂ) (A t : ℝ) :=
  right x.val ℏ m z A t - ((Disk.region z A).split C m).entropy x t

/-- Domain of the one-sided expectation values for the patch.
The earlier entropy is required for each sufficiently small area
separately. No uniform earlier time is required. -/
structure PatchDomain (x : State C.space) (ℏ m : ℝ) (z : ℂ) (A : ℝ) : Prop where
  earlier : ((Disk.region z A).split C m).Earlier x
  inside_section : ∀ u, IntegrableOn (stress x.val ℏ u) (Disk.disk z A)
  continuous : Continuous (flux x.val ℏ z A)
  tail : ∃ v > 0, IntegrableOn (flux x.val ℏ z A) (Ioi v) ∧
    IntegrableOn (fun u => u * flux x.val ℏ z A u) (Ioi v)
  outside_section : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
    IntegrableOn (stress x.val ℏ u) (Disk.disk z A)ᶜ
  exterior : IntegrableOn (fun u =>
    u * ∫ y in (Disk.disk z A)ᶜ, stress x.val ℏ u y) (Ioi 0)

structure RegularState (x : State C.space) (ℏ m : ℝ) : Prop where
  positive : 0 < ℏ
  smooth : ∀ᵐ z, SmoothAt x.val ℏ z

structure Local (x : State C.space) (ℏ m : ℝ) (z : ℂ) : Prop where
  atPoint : SmoothAt x.val ℏ z
  continuous : ContinuousAt (stress x.val ℏ 0) z
  patches : ∀ᶠ A in 𝓝[>] (0:ℝ), PatchDomain x ℏ m z A

variable {x : State C.space} {ℏ m : ℝ} {z : ℂ}

/-- Domain of the iterated integral in the localized Noether charge. -/
def FinitePart (x : Space C) (ℏ m : ℝ) (B : Region) (t : ℝ) (R : Set ℂ) (b : ℝ) :=
  (∀ᵐ u ∂volume.restrict (Ioi b), IntegrableOn (generator x B ℏ m t u) R) ∧
  IntegrableOn (fun u => ∫ y in R, generator x B ℏ m t u y) (Ioi b)

theorem finite_part {B : Region} {t b : ℝ} {R : Set ℂ}
    (reg : RegularState x ℏ m)
    (motion : ∀ᵐ y ∂volume.restrict R, ∀ᶠ n in atTop, ∀ p ∈ window y n,
      (B.moveBy C t).height p = C.height p + b)
    (i : ∀ᵐ u ∂volume.restrict (Ioi b), IntegrableOn (stress x.val ℏ u) R)
    (j : IntegrableOn (fun u => (u-b)*(∫ y in R, stress x.val ℏ u y)) (Ioi b)) :
    FinitePart x.val ℏ m B t R b := by
  have e (u : ℝ) : generator x.val B ℏ m t u =ᵐ[volume.restrict R]
      fun y => 2*π*((u-b)*stress x.val ℏ u y) := by
    filter_upwards [ae_restrict_of_ae reg.smooth,motion] with y hy p
    exact generator_eq B m t b hy p u
  constructor
  · filter_upwards [i] with u hu
    exact ((hu.const_mul (u-b)).const_mul (2*π)).congr (e u).symm
  refine (j.const_mul (2*π)).congr (ae_of_all _ fun u => ?_)
  dsimp only
  rw [integral_congr_ae (e u),integral_const_mul,integral_const_mul]

theorem PatchDomain.inside_finite {A : ℝ} (d : PatchDomain x ℏ m z A)
    (r : RegularState x ℏ m) (t : ℝ) :
    FinitePart x.val ℏ m (Disk.region z A) t (Disk.disk z A) t := by
  refine finite_part r ((ae_interior z A).mono fun _ h => inside C z A h t)
    (.of_forall d.inside_section) ?_
  obtain ⟨v,_,i,j⟩ := d.tail
  have a : IntegrableOn (fun u => (u-t)*flux x.val ℏ z A u) (Ioi v) := by
    simp only [sub_mul]
    exact j.sub (i.const_mul t)
  rcases le_total v t with h|h
  · exact a.mono_set (Ioi_subset_Ioi h)
  have b : IntegrableOn (fun u => (u-t)*flux x.val ℏ z A u) (Ioc t v) :=
    ((continuous_id'.sub continuous_const).mul d.continuous).integrableOn_Ioc
  have k := b.union a
  rw [Ioc_union_Ioi_eq_Ioi h] at k
  exact k

theorem PatchDomain.outside_finite {A : ℝ} (d : PatchDomain x ℏ m z A)
    (r : RegularState x ℏ m) (t : ℝ) :
    FinitePart x.val ℏ m (Disk.region z A) t (Disk.disk z A)ᶜ 0 := by
  refine finite_part r ?_ d.outside_section ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet (Disk.disk z A)ᶜ from
      measurableSet_closedBall.compl)] with y hy
    exact outside C z A hy t
  simpa only [sub_zero] using d.exterior

theorem evaluated (r : RegularState x ℏ m) (h : Local x ℏ m z) :
    ∀ᶠ A in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ),
      FinitePart x.val ℏ m (Disk.region z A) t (Disk.disk z A) t ∧
      FinitePart x.val ℏ m (Disk.region z A) t (Disk.disk z A)ᶜ 0 ∧
      Integrable (fun p => p) (((Disk.region z A).split C m).law x t) := by
  filter_upwards [h.patches] with A d
  let q := (Disk.region z A).split C m
  obtain ⟨l,hl,i⟩ := d.earlier
  have f := (q.logarithm x l).1.mpr i
  filter_upwards [lt_mem_nhds hl] with t ht
  refine ⟨d.inside_finite r t,d.outside_finite r t,(q.logarithm x t).1.mp ?_⟩
  exact f.shrink (NullPatch.norm_vacuum (vacuum m) (vacuum m) q.product) x.property
    (NullPatch.cyclic (vacuum m) (vacuum m) q.product t)
    (NullPatch.growing (vacuum m) (vacuum m) q.product (le_of_lt ht))

end
end FromAxioms.NullStress
