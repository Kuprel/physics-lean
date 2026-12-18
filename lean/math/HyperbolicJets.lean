import math.MaxwellConstraints

/-!
# Spatial jets with a common compact support

Space and time are continuous, even in the difference equations. Keeping
the spatial support fixed lets us differentiate slice integrals and use
a single set of bounds on each compact time interval.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

abbrev Index := Fin 3
abbrev Word := List Index
abbrev Vector (ι : Type) := ι → Scalar

def jet : Word → Scalar → Scalar
  | [], f => f
  | i :: w, f => dir (axis i) (jet w f)

@[simp] theorem jet_nil (f) : jet [] f = f := rfl

@[simp] theorem jet_cons (i w f) :
    jet (i :: w) f = dir (axis i) (jet w f) := rfl

variable {f g : Scalar} {K : Set Space} {ι : Type}

theorem smooth_jet (hf : ContDiff ℝ ∞ f) (w) : ContDiff ℝ ∞ (jet w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact smooth_dir _ ih

theorem jet_dir (hf : ContDiff ℝ ∞ f) (w) (v) :
    jet w (dir v f) = dir v (jet w f) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet_cons,ih,commute (smooth_jet hf w),jet_cons]

theorem jet_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w) :
    jet w (f+g) = jet w f + jet w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons,ih,dir_add (smooth_jet hf w) (smooth_jet hg w)]
    rfl

theorem jet_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w) :
    jet w (f-g) = jet w f - jet w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons,ih,dir_sub (smooth_jet hf w) (smooth_jet hg w)]
    rfl

@[simp] theorem jet_zero (w) : jet w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet_cons,ih,dir_null]

theorem smooth_sum {I : Type} (s : Finset I) {F : I → Scalar}
    (h : ∀ i, ContDiff ℝ ∞ (F i)) : ContDiff ℝ ∞ (∑ i ∈ s, F i) :=
  by
    simpa only [← Finset.sum_apply] using (ContDiff.sum (s := s) (fun i _ => h i))

theorem dir_sum {I : Type} (s : Finset I) {F : I → Scalar}
    (h : ∀ i, ContDiff ℝ ∞ (F i)) (v) :
    dir v (∑ i ∈ s, F i) = ∑ i ∈ s, dir v (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dir_null]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,dir_add (h i) (smooth_sum s h),ih]

theorem jet_sum {I : Type} (s : Finset I) {F : I → Scalar}
    (h : ∀ i, ContDiff ℝ ∞ (F i)) (w) :
    jet w (∑ i ∈ s, F i) = ∑ i ∈ s, jet w (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,jet_add (h i) (smooth_sum s h),ih]

structure Localized (K : Set Space) (f : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ f
  outside : ∀ p : Event, p.2 ∉ K → f p = 0

namespace Localized

theorem zero : Localized K 0 := ⟨contDiff_const,fun _ _ => rfl⟩

theorem add (hf : Localized K f) (hg : Localized K g) : Localized K (f+g) :=
  ⟨hf.smooth.add hg.smooth,fun p hp => by simp [hf.outside p hp,hg.outside p hp]⟩

theorem sub (hf : Localized K f) (hg : Localized K g) : Localized K (f-g) :=
  ⟨hf.smooth.sub hg.smooth,fun p hp => by simp [hf.outside p hp,hg.outside p hp]⟩

theorem mul (hf : Localized K f) (hg : ContDiff ℝ ∞ g) : Localized K (f*g) :=
  ⟨hf.smooth.mul hg,fun p hp => by simp [hf.outside p hp]⟩

theorem sum (s : Finset ι) {F : Vector ι} (h : ∀ i, Localized K (F i)) :
    Localized K (∑ i ∈ s, F i) :=
  ⟨smooth_sum s (fun i => (h i).smooth),fun p hp => by
    simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (h i).outside p hp⟩

theorem diff (hf : Localized K f) (hk : IsCompact K) (v) :
    Localized K (dir v f) := by
  refine ⟨smooth_dir v hf.smooth,fun p hp => ?_⟩
  have z : f =ᶠ[𝓝 p] 0 := (continuous_snd.continuousAt.eventually
    (hk.isClosed.isOpen_compl.eventually_mem hp)).mono fun x hx => hf.outside x hx
  rw [dir,z.fderiv_eq]
  exact congrFun (dir_null v) p

theorem jets (hf : Localized K f) (hk : IsCompact K) (w) :
    Localized K (jet w f) := by
  induction w with
  | nil => exact hf
  | cons _ _ ih => exact ih.diff hk _

theorem bound (hf : Localized K f) (hk : IsCompact K) (a R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Event, |p.1-a| ≤ R → |f p| ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=a-R) (b:=a+R)).prod hk).exists_bound_of_continuousOn
    hf.smooth.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun p hp => ?_⟩
  by_cases hx : p.2 ∈ K
  · rw [← Real.norm_eq_abs]
    exact (hC p ⟨⟨by linarith [(abs_le.mp hp).1],by linarith [(abs_le.mp hp).2]⟩,hx⟩).trans
      (le_max_left _ _)
  · rw [hf.outside p hx,abs_zero]
    exact le_max_right _ _

end Localized

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i : Index => (words n).image (List.cons i))

@[simp] theorem mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons i w => simp [words,ih]

theorem common_bound {I : Type*} (s : Finset I) (P : I → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ C : ℝ, P i C)
    (mono : ∀ i ∈ s, ∀ {C D}, P i C → C ≤ D → P i D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ s, P i C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B,hb⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨C,hC,hc⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => mono j (Finset.mem_insert_of_mem hj))
    refine ⟨max B C,hC.trans (le_max_right _ _),fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|he
    · exact mono _ hj hb (le_max_left _ _)
    · exact mono _ hj (hc j he) (le_max_right _ _)

def Cap (n : ℕ) (u : Vector ι) (t B : ℝ) :=
  ∀ i w, List.length w ≤ n → ∀ x, |jet w (u i) (t,x)| ≤ B

theorem cap [Fintype ι] (n : ℕ) {u : Vector ι} (hu : ∀ i, Localized K (u i))
    (hk : IsCompact K) (a R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |t-a| ≤ R → Cap n u t C := by
  obtain ⟨C,hc,H⟩ := common_bound (Finset.univ ×ˢ words n)
    (fun i : ι × Word => fun B => ∀ p : Event, |p.1-a| ≤ R → |jet i.2 (u i.1) p| ≤ B)
    (fun i _ => ((hu i.1).jets hk i.2).bound hk a R |>.imp fun _ h => h.2)
    (fun _ _ _ _ h l p hp => (h p hp).trans l)
  exact ⟨C,hc,fun t ht i w hw x => H (i,w)
    (Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_words.mpr hw⟩) (t,x) ht⟩

end
end Theory.Hyperbolic
