import math.WilsonRectangle

/-!
# Haar measure in axial link and plaquette coordinates

Process the horizontal links from the top down. Replacing one link by
the ratio with the one below is left translation by a multiplier
independent of the integration variable. This proves invariance without
postulating a Jacobian or statistical independence of Wilson observables.
-/
namespace Theory.Wilson
noncomputable section
open MeasureTheory
variable {G Z E : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [DecidableEq Z] [TopologicalSpace E] [Group E] {w h : ℕ}

def link (p : Grid w h Z G E) (a : Fin w) (j : ℕ) (z : Z) :=
  if e : 0 < j ∧ j ≤ h then p.1 (a,⟨j-1,by omega⟩) z else 1

omit [DecidableEq Z] [IsTopologicalGroup G] [Group E] in
theorem link_cont (a : Fin w) (j : ℕ) (z : Z) :
    Continuous (fun p : Grid w h Z G E => link p a j z) := by
  unfold link
  split <;> fun_prop

def ratios (s : Finset (Tiles w h × Z)) : C(Grid w h Z G E,Grid w h Z G E) :=
  ⟨fun p => (fun i y => if (i,y) ∈ s then (link p i.1 i.2.val y)⁻¹ * p.1 i y
    else p.1 i y, p.2), by
    refine Continuous.prodMk (continuous_pi fun i => continuous_pi fun y => ?_) continuous_snd
    by_cases hy : (i,y) ∈ s
    · simp only [ite_eq_left hy]
      exact (link_cont _ _ _).inv.mul (by fun_prop)
    · simp only [ite_eq_right hy]
      fun_prop⟩

omit [IsTopologicalGroup G] [TopologicalSpace E] [TopologicalSpace G] in
theorem earlier (p : Grid w h Z G E) (i : Tiles w h) (z : Z) (g : G) (a : Fin w)
    (k : ℕ) (hk : k ≤ i.2.val) (y : Z) :
    link (single i z g * p) a k y = link p a k y := by
  unfold link
  split
  · rename_i h
    rw [single,read_shift,ite_eq_right]
    intro he
    have he' := congrArg (fun b : Tiles w _ => b.2.val) he
    simp only at he'
    omega
  · rfl

variable [IsTopologicalGroup E]

def shear (i : Tiles w h) (z : Z) : C(Grid w h Z G E,Grid w h Z G E) :=
  ⟨fun p => single i z (link p i.1 i.2.val z)⁻¹ * p,
    ((single_cont z i).comp (link_cont _ _ _).inv).mul continuous_id⟩

omit [IsTopologicalGroup G] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalGroup E] in
theorem single_mul (i : Tiles w h) (z : Z) (g x : G) :
    (single i z g : Grid w h Z G E) * single i z x = single i z (g*x) := by
  ext j y
  · by_cases hj : j = i <;> by_cases hy : y = z <;> simp [single,shift,hj,hy]
  · simp [single,shift]


theorem ratios_step (s : Finset (Tiles w h × Z)) (i : Tiles w h) (z : Z) (hi : (i,z) ∈ s)
    (hm : ∀ j ∈ s, j.1.2.val ≤ i.2.val) :
    (ratios s : C(Grid w h Z G E,Grid w h Z G E)) =
      (ratios (s.erase (i,z))).comp (shear i z) := by
  ext p j y
  · by_cases e : (j,y) = (i,z)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp [ratios,shear,hi,single,read_shift]
    have hd : (shear i z p).1 j y = p.1 j y := by
      by_cases hj : j = i
      · have hy : y ≠ z := fun h => e (by rw [h,hj])
        simp [shear,single,read_shift,hj,hy]
      · simp [shear,single,read_shift,hj]
    simp only [ratios,ContinuousMap.comp_apply,ContinuousMap.coe_mk,Finset.mem_erase,
      e,ne_eq,not_false_eq_true,true_and,hd]
    split
    · rename_i hj
      rw [shear,ContinuousMap.coe_mk,earlier _ _ _ _ _ _ (hm (j,y) hj)]
    · rfl
  · simp [ratios,shear,single,shift]

variable [Fintype Z]
variable [CompactSpace G] [CompactSpace E] [MeasurableSpace G] [MeasurableSpace E]
  [BorelSpace G] [BorelSpace E] [SecondCountableTopology G] [SecondCountableTopology E]
  (μ : Measure (Grid w h Z G E)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include ν in
theorem shear_avg (i : Tiles w h) (z : Z) (f : C(Grid w h Z G E,ℝ)) :
    avg μ (f.comp (shear i z)) = avg μ f := by
  rw [refresh z μ ν _ i,refresh z μ ν f i]
  apply integral_congr_ae
  filter_upwards with p
  simp only [ContinuousMap.comp_apply,shear,ContinuousMap.coe_mk,
    earlier _ _ _ _ _ _ le_rfl,← mul_assoc,single_mul]
  exact integral_mul_left_eq_self (μ := ν) (fun g => f (single i z g * p)) _


include ν in
theorem haar_ratios (s : Finset (Tiles w h × Z)) (f : C(Grid w h Z G E,ℝ)) :
    avg μ (f.comp (ratios s)) = avg μ f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · have e : f.comp (ratios ∅) = f := by
        ext p
        simp [ratios]
      rw [e]
    obtain ⟨⟨i,z⟩,hi,hm⟩ := Finset.exists_max_image s (fun j => j.1.2.val) hs
    rw [ratios_step s i z hi hm]
    exact (shear_avg μ ν i z (f.comp (ratios (s.erase (i,z))))).trans
      (ih _ (Finset.erase_ssubset hi))

omit [CompactSpace G] [CompactSpace E] [MeasurableSpace G] [MeasurableSpace E] [BorelSpace G]
    [BorelSpace E] [SecondCountableTopology G] [SecondCountableTopology E] [IsTopologicalGroup E]
    [Group E] in
theorem recover (p : Grid w h Z G E) (z : Z) (a : Fin w) (j : ℕ) (hj : j ≤ h) :
    bond z a j (ratios Finset.univ p) = link p a j z := by
  induction j with
  | zero => simp [link,bond,row,line]
  | succ j ih =>
    let b : Fin h := ⟨j,hj⟩
    have he := difference z (ratios Finset.univ p) a b
    rw [inv_mul_eq_iff_eq_mul] at he
    change bond z a (j+1) (ratios Finset.univ p) = _ at he
    rw [he]
    change bond z a j _ * _ = _
    rw [ih (by omega)]
    simp only [ratios,ContinuousMap.coe_mk,Finset.mem_univ,↓reduceIte,b,mul_inv_cancel_left]
    simp [link,hj]


variable {n D : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype D]
  (R : Colour G n) (z : Z) (S : D → Side w h Z G E) (B : C(E,ℝ))

def boundary : C(Grid w h Z G E,ℝ) :=
  ⟨fun p => R.χ (((List.finRange w).map fun a => link p a h z).prod),
    R.χ.continuous.comp (continuous_list_prod _ (fun _ _ => link_cont _ _ _))⟩

omit [CompactSpace G] [CompactSpace E] [MeasurableSpace G] [MeasurableSpace E] [BorelSpace G]
    [BorelSpace E] [SecondCountableTopology G] [SecondCountableTopology E] [IsTopologicalGroup E]
    [Group E] [Nonempty n] in
theorem boundary_eq :
    (boundary R z : C(Grid w h Z G E,ℝ)) =
      (loop R z (tiles w h)).comp (ratios Finset.univ) := by
  ext p
  simp only [boundary,loop,ContinuousMap.coe_mk,ContinuousMap.comp_apply,top,
    recover _ _ _ _ le_rfl]

def linkMean (β : ℝ) :=
  let F := (weighted (remainderAction R S B) (column R) (tiles w h).toFinset β).comp
    (ratios Finset.univ)
  avg μ (boundary R z * F) / avg μ F

omit [Nonempty n] in
include ν in
theorem link_eq (β : ℝ) : linkMean μ R z S B β = rectangle R z S B μ β := by
  let F := weighted (remainderAction R S B) (column R) (tiles w h).toFinset β
  rw [linkMean,boundary_eq]
  change avg μ ((loop R z (tiles w h) * F : C(Grid w h Z G E,ℝ)).comp (ratios Finset.univ)) /
    avg μ (F.comp (ratios Finset.univ)) = _
  rw [haar_ratios μ ν,haar_ratios μ ν]
  rfl

open Filter Topology in
/-- Leading strong-coupling law in the original horizontal link variables. -/
theorem area_law [ν.IsMulRightInvariant] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] :
    0 < R.coeff ν ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in 𝓝 0,
      |linkMean μ R z S B β - (β * R.coeff ν)^(w*h)| ≤ C * |β|^(w*h+1) := by
  simp_rw [link_eq μ ν]
  exact rectangle_bound R z S B μ ν


end
end Theory.Wilson
