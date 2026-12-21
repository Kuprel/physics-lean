import CheckMirror
import math.WallReplicaScore

/-!
# Fixed copy count for the physical Wilson action

The ratio bound counts only plaquettes incident on visible links. A
link in four dimensions meets at most six of them, including on the
smallest periodic boxes. The argument covers both signs of the coupling.
-/
namespace WilsonPublicCheck.WallPlaquettes
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set YangMills Wilson WilsonResampling Mirror
open WallMarginal WallReplicaScore
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {l : ℕ+}

def around (e : Link l) (q : {i : Axis // i ≠ e.2} × Bool) : Face l :=
  let j := q.1.val
  let x := if q.2 then e.1 - unitStep l j else e.1
  if h : e.2 < j then (x,⟨(e.2,j),h⟩) else
    (x,⟨(j,e.2),lt_of_le_of_ne (le_of_not_gt h) q.1.property⟩)

def neighbors (e : Link l) := Finset.univ.image (around e)

theorem incident {e : Link l} {p : Face l} (h : e ∈ boundary p) : p ∈ neighbors e := by
  rcases p with ⟨x,⟨⟨i,j⟩,a⟩⟩
  change i < j at a
  rw [neighbors,Finset.mem_image]
  rcases h with h|h|h|h <;> subst e
  · exact ⟨(⟨j,a.ne'⟩,false),Finset.mem_univ _,by simp [around,a]⟩
  · exact ⟨(⟨i,a.ne⟩,true),Finset.mem_univ _,by simp [around,a.not_gt]⟩
  · exact ⟨(⟨j,a.ne'⟩,true),Finset.mem_univ _,by simp [around,a]⟩
  · exact ⟨(⟨i,a.ne⟩,false),Finset.mem_univ _,by simp [around,a.not_gt]⟩

theorem six (e : Link l) : (neighbors e).card ≤ 6 := by
  have k : Fintype.card {i : Axis // i ≠ e.2} = 3 := by
    rw [Fintype.card_subtype_compl (fun i => i = e.2),Fintype.card_subtype_eq]
    simp [Axis]
  apply Finset.card_image_le.trans
  simp [Fintype.card_prod,k]

def count (A : Set (Link l)) := (touches boundary A).card

theorem surface (A : Set (Link l)) : count A ≤ 6 * A.toFinset.card := by
  have d : touches boundary A ⊆ A.toFinset.biUnion neighbors := by
    intro p hp
    obtain ⟨e,u,v⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_biUnion.mpr ⟨e,Set.mem_toFinset.mpr v,incident u⟩
  apply (Finset.card_le_card d).trans
  apply Finset.card_biUnion_le.trans
  simpa [mul_comm] using Finset.sum_le_sum (s := A.toFinset) (fun e _ => six e)

def ratio (β : ℝ) (A : Set (Link l)) := Real.exp (count A * (2 * |β|))

theorem oscillation (β : ℝ) (p : Face l) (x y : Configuration g l) :
    action g l β p y - action g l β p x ≤ 2 * |β| := by
  have a (u : Configuration g l) : 0 ≤ cost u p ∧ cost u p ≤ 2 := by
    simpa [action] using face_cost (β := 1) zero_le_one p u
  have z : |cost y p - cost x p| ≤ 2 := abs_le.mpr (by constructor <;> linarith [a x,a y])
  change β * cost y p - β * cost x p ≤ _
  rw [← mul_sub,mul_comm 2]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left z (abs_nonneg _)

theorem bound (g : GaugeGroup) (β : ℝ) (A : Set (Link l)) :
    Ratio (density (action g l β)) A (ratio β A) := by
  simpa only [Finset.sum_const,nsmul_eq_mul,count,ratio] using
    local_terms (action_uses g l β) (w := fun _ => 2*|β|) (oscillation β) A

variable (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ)

def trial (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :=
  finiteScore (productLaw l ν) (density (action g l β)) A (ratio β A) ⌈ratio β A⌉₊ f

theorem certified [ν.IsHaarMeasure] (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :
    let opt := wallVariance (productLaw l ν) (density (action g l β)) (density_pos _) Aᶜ f +
      ‖∫ x, f x ∂wilsonLaw g l β ν‖^2
    8 * opt ≤ 9 * trial ν β A f ∧ trial ν β A f ≤ opt := by
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right _
  rw [law_eq]
  exact estimate (productLaw l ν) _ A (density_pos _) (Real.exp_pos _) (bound g β A) f

end
end WilsonPublicCheck.WallPlaquettes

#print axioms WilsonPublicCheck.WallPlaquettes.around
#print axioms WilsonPublicCheck.WallPlaquettes.neighbors
#print axioms WilsonPublicCheck.WallPlaquettes.incident
#print axioms WilsonPublicCheck.WallPlaquettes.six
#print axioms WilsonPublicCheck.WallPlaquettes.count
#print axioms WilsonPublicCheck.WallPlaquettes.surface
#print axioms WilsonPublicCheck.WallPlaquettes.ratio
#print axioms WilsonPublicCheck.WallPlaquettes.oscillation
#print axioms WilsonPublicCheck.WallPlaquettes.bound
#print axioms WilsonPublicCheck.WallPlaquettes.trial
#print axioms WilsonPublicCheck.WallPlaquettes.certified
