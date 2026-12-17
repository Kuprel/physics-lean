import FromAxioms.TimeDisintegration
import FromAxioms.SliceLinear
import FromAxioms.TimeEuclidean

/-!
# Vectors of ordinary products of time slices

Before ordering the times, the state norm controls the vector of a
product of spatial sections. This gives continuity even at a collision
of two times and at the reflection plane.
-/
namespace FromAxioms.TimeLayers
open Filter Topology MeasureTheory Finset
open SectionDecay (Times Tests q)
open TimeDisintegration (row)
open SmearFourth (Weak)
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open BulkState (algebra state)
open SliceSources (Source data)
open SliceLift (ket)
open BulkPackets (Slab)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} (ht : Weak t)

def product (F : Tests k) (s : Times k) := ∏ i, row ht F s i

theorem variance (F : Tests k) (a : algebra ht) :
    Continuous (fun s => state ht ((product ht F s - a)^2)) := by
  have e : Continuous (fun s : Times k => Fin.append s s) := by
    apply continuous_pi
    intro i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;>
      exact continuous_apply _
  have d : Continuous (fun s => state ht (product ht F s ^ 2)) := by
    have b := (TimeDisintegration.continuous ht (Fin.append F F) univ 1).comp e
    simpa only [Function.comp_def,one_mul,Fin.prod_univ_add,row,Fin.append_left,
      Fin.append_right,product,sq] using b
  have f : Continuous (fun s => state ht (a * product ht F s)) :=
    TimeDisintegration.continuous ht F univ a
  simp_rw [show ∀ b : algebra ht, (b-a)^2 = b^2-(a*b+a*b)+a^2 by intro b; ring,
    map_add,map_sub,map_add]
  exact (d.sub (f.add f)).add continuous_const

theorem exists_source (F : Tests k) (s : Times k) (p : ∀ i, 0 ≤ s i)
    (B : Finset (Fin k)) : ∃ x : Source ht, x.val = ∏ i ∈ B, row ht F s i := by
  induction B using Finset.induction_on with
  | empty => exact ⟨SliceSources.unit ht,(prod_empty).symm⟩
  | @insert i B b ih =>
    obtain ⟨y,h⟩ := ih
    refine ⟨SliceSources.mul ht (SliceSources.atom ht (F i) (p i)) y,?_⟩
    rw [prod_insert b,← h]
    rfl

def clamp (s : Times k) : Times k := fun i => max (s i) 0

def source (F : Tests k) (s : Times k) : Source ht :=
  (exists_source ht F (clamp s) (fun _ => le_max_right _ _) univ).choose

theorem source_val (F : Tests k) (s : Times k) :
    (source ht F s).val = product ht F (clamp s) :=
  (exists_source ht F (clamp s) (fun _ => le_max_right _ _) univ).choose_spec

theorem raw (F : Tests k) {s : Times k} (p : ∀ i, 0 ≤ s i) :
    (source ht F s).val = product ht F s := by
  rw [source_val,show clamp s = s from funext fun i => max_eq_left (p i)]

variable {ht} (A : Model ht)

def layer (F : Tests k) (s : Times k) := ket A (source ht F s)

theorem estimate (x y : Source ht) :
    ‖ket A x - ket A y‖^2 ≤ state ht ((x.val-y.val)^2) := by
  unfold ket
  rw [← map_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _) (PacketLift.project_le _ A _) 2).trans
    (PacketLift.dist_le _ _ _)

theorem continuous (F : Tests k) : Continuous (layer A F) := by
  have l : Continuous (@clamp k) :=
    continuous_pi fun i => (continuous_apply i).max continuous_const
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have u : Tendsto (fun r => state ht (((source ht F r).val-(source ht F s).val)^2))
      (𝓝 s) (𝓝 0) := by
    simp only [source_val]
    simpa only [Function.comp_def,sub_self,zero_pow (by decide : 2 ≠ 0),map_zero] using
      ((variance ht F (product ht F (clamp s))).comp l).tendsto s
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have p := u.sqrt
  rw [Real.sqrt_zero] at p
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => Real.le_sqrt_of_sq_le
    (estimate A _ _)) p

def positive (k : ℕ) := {s : Times k | ∀ i, 0 ≤ s i}
def vector (F : Tests k) : Times k → K A := (positive k).indicator (layer A F)

theorem zero {x : Source ht} (h : x.val = 0) : ket A x = 0 := by
  have b := SliceLift.matrix A x x
  rw [PositiveTime.pairing,h,zero_mul,map_zero,Complex.ofReal_zero] at b
  exact inner_self_eq_zero.mp b

theorem compact {F : Tests k} (h : ∀ i, Slab (F i)) :
    ∀ i, SliceIntegral.CompactTime (F i) := by
  intro i
  obtain ⟨C,d⟩ := h i
  refine ⟨C,by positivity,fun s p x => ?_⟩
  by_contra a
  obtain ⟨b,e⟩ := d (s,x) a
  exact p.not_ge ((abs_of_nonneg b).le.trans e)

theorem bound {F : Tests k} (h : ∀ i, Slab (F i)) :
    ∃ B : Set (Times k), IsCompact B ∧ vector A F = B.indicator (layer A F) := by
  choose C d using h
  let R : Times k := fun i => C i
  refine ⟨Set.Icc 0 R,isCompact_Icc,?_⟩
  funext s
  by_cases b : s ∈ positive k
  · rw [vector,Set.indicator_of_mem b]
    by_cases a : s ≤ R
    · exact (Set.indicator_of_mem (show s ∈ Set.Icc 0 R from ⟨b,a⟩) _).symm
    rw [Set.indicator_of_notMem (show s ∉ Set.Icc 0 R from fun q => a q.2)]
    obtain ⟨i,p⟩ := not_forall.mp (show ¬∀ i, s i ≤ R i from a)
    have m : row ht F s i = 0 := SliceSections.zero ht _ _ fun x =>
      by_contra fun v => p (d i (s i,x) v).2
    exact zero A ((raw ht F b).trans (prod_eq_zero (mem_univ i) m))
  rw [vector,Set.indicator_of_notMem b,
    Set.indicator_of_notMem (show s ∉ Set.Icc 0 R from fun q => b q.1)]

theorem integrable {F : Tests k} (h : ∀ i, Slab (F i)) : Integrable (vector A F) volume := by
  obtain ⟨B,b,e⟩ := bound A h
  rw [e]
  exact (ContinuousOn.integrableOn_compact b (continuous A F).continuousOn).integrable_indicator b.measurableSet

end
end FromAxioms.TimeLayers
