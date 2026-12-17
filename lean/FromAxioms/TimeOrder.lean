import FromAxioms.TimeFlux

/-!
# Flux through a time-ordering surface

On the region where one insertion precedes another, integration of a
divergence leaves exactly two terms at equal times. If the currents
cancel there in a limit with an integrable bound, the integral vanishes.
-/
namespace FromAxioms.TimeOrder
open Filter Topology MeasureTheory Function Set
open TimeFlux (Current)
open TimeDecay (Bounded)
open SectionDecay (Times tail)
noncomputable section
variable {k n : ℕ}

def before (i j : Fin k) := {r : Times k | r i < r j}

theorem measurable (i j : Fin k) : MeasurableSet (before i j) :=
  (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet

variable {i j m : Fin (n+1)}

def other (i j : Fin (n+1)) (u : Times n) := (i.insertNth (α := fun _ => ℝ) 0 u) j

theorem fixed (h : j ≠ i) (u : Times n) (x : ℝ) :
    (i.insertNth (α := fun _ => ℝ) x u) j = other i j u := by
  rw [← Fin.update_insertNth (α := fun _ => ℝ) i (0:ℝ) x u,update_of_ne h]
  rfl

def surface (i j : Fin (n+1)) (u : Times n) : Times (n+1) :=
  i.insertNth (other i j u) u

theorem surface_cont (i j : Fin (n+1)) : Continuous (surface i j) := by
  have a : Continuous (other i j) :=
    (continuous_apply j).comp ((TimeDecay.insert_cont i).comp
      (continuous_const.prodMk continuous_id))
  exact (TimeDecay.insert_cont i).comp (a.prodMk continuous_id)

theorem equal (h : i ≠ j) (u : Times n) : surface i j u i = surface i j u j := by
  rw [surface,Fin.insertNth_apply_same,fixed h.symm]

variable (c : Current (n+1))

theorem split (i j m : Fin (n+1)) :
    (∫ r in before i j, c.d m r) = ∫ u : Times n, ∫ x : ℝ,
      (before i j).indicator (c.d m) (m.insertNth x u) := by
  rw [← integral_indicator (measurable i j)]
  exact TimeFlux.fubini m ((c.bound m).integrable.indicator (measurable i j))

theorem left (h : i ≠ j) :
    (∫ r in before i j, c.d i r) = ∫ u, c.J i (surface i j u) := by
  rw [split]
  congr 1
  funext u
  have e : (fun x : ℝ => (before i j).indicator (c.d i) (i.insertNth x u)) =
      (Iio (other i j u)).indicator (fun x => c.d i (i.insertNth x u)) := by
    funext x
    simp only [indicator,before,mem_ofPred_eq,Fin.insertNth_apply_same,fixed h.symm,mem_Iio]
  rw [e,integral_indicator measurableSet_Iio]
  exact c.left i u _

theorem right (h : i ≠ j) :
    (∫ r in before i j, c.d j r) = -(∫ u, c.J j (surface j i u)) := by
  rw [split,← integral_neg]
  congr 1
  funext u
  have e : (fun x : ℝ => (before i j).indicator (c.d j) (j.insertNth x u)) =
      (Ioi (other j i u)).indicator (fun x => c.d j (j.insertNth x u)) := by
    funext x
    simp only [indicator,before,mem_ofPred_eq,Fin.insertNth_apply_same,fixed h,mem_Ioi]
  rw [e,integral_indicator measurableSet_Ioi]
  exact c.right j u _

theorem off (a : i ≠ m) (b : j ≠ m) : (∫ r in before i j, c.d m r) = 0 := by
  rw [split]
  have e (u : Times n) :
      (∫ x : ℝ, (before i j).indicator (c.d m) (m.insertNth x u)) = 0 := by
    by_cases p : other m i u < other m j u
    · simpa only [indicator,before,mem_ofPred_eq,fixed a,fixed b,if_pos p] using
        c.integral_line m u
    simp only [indicator,before,mem_ofPred_eq,fixed a,fixed b,if_neg p,integral_zero]
  simp only [e,integral_zero]

variable {X : Type*} {l : Filter X} [l.IsCountablyGenerated] {C : X → Current (n+1)}

theorem trace (h : i ≠ j) {B : ℝ} (p : 0 ≤ B) (b : ∀ x, Bounded ((C x).J i) B)
    (a : ∀ r : Times (n+1), r i = r j → Tendsto (fun x => (C x).J i r) l (𝓝 0)) :
    Tendsto (fun x => ∫ u, (C x).J i (surface i j u)) l (𝓝 0) := by
  rw [← integral_zero (α := Times n) (μ := volume) (G := ℂ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => tail u * B)
    (Eventually.of_forall fun x => (((C x).decay i).cont.comp
      (surface_cont i j)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun u => ?_)
    (SectionDecay.integrable.mul_const B)
    (ae_of_all _ fun u => a _ (equal h u))
  exact (b x _).trans (mul_le_mul_of_nonneg_right (TimeDecay.mono_insert _ _ _) p)

theorem cancel (h : i ≠ j)
    (b : ∀ m, ∃ B, 0 ≤ B ∧ ∀ x, Bounded ((C x).J m) B)
    (a : ∀ m (r : Times (n+1)), r i = r j → Tendsto (fun x => (C x).J m r) l (𝓝 0)) :
    Tendsto (fun x => ∫ r in before i j, (C x).total r) l (𝓝 0) := by
  have d (m : Fin (n+1)) :
      Tendsto (fun x => ∫ r in before i j, (C x).d m r) l (𝓝 0) := by
    obtain ⟨B,p,w⟩ := b m
    by_cases u : m = i
    · subst m
      simpa only [left _ h] using trace h p w (a i)
    by_cases v : m = j
    · subst m
      simpa only [right _ h,neg_zero] using (trace h.symm p w (fun r e => a j r e.symm)).neg
    simp only [off _ (Ne.symm u) (Ne.symm v)]
    exact tendsto_const_nhds
  have e (x : X) : (∫ r in before i j, (C x).total r) =
      ∑ m, ∫ r in before i j, (C x).d m r :=
    integral_finsetSum _ fun m _ => ((C x).bound m).integrable.integrableOn
  simpa only [e,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun m _ => d m

end
end FromAxioms.TimeOrder
