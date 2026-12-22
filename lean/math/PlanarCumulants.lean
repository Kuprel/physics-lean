import math.PlanarAlgebra
import math.PlanarCancellation
import math.FaceCumulant

/-!
# From ordinary moments to connected rank expansions

Suppose the ordinary continuum moments of all nonempty subfamilies
have even rank expansions. Then the only extra estimate needed to
obtain all orders for the rescaled cumulant is a bound at the
expected leading power. This implication is independent of Haar models.
-/
namespace Theory.PlanarRates
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter Topology HaarGraph
open scoped Classical

def expandable (f : Series) : Prop := ∃ c, evenExpansion f c

variable {ι : Type*}

theorem sum (s : Finset ι) (f : ι → Series) (e : ∀ i ∈ s, expandable (f i)) :
    expandable (fun N => ∑ i ∈ s, f i N) := by
  induction s using Finset.induction_on with
  | empty => simpa using (show expandable (fun _ => 0) from ⟨_,const 0⟩)
  | @insert i s h ih =>
    obtain ⟨c,a⟩ := e i (Finset.mem_insert_self _ _)
    obtain ⟨d,b⟩ := ih (fun j p => e j (Finset.mem_insert_of_mem p))
    refine ⟨_,PlanarRates.congr ?_ (add a b)⟩
    filter_upwards with N
    rw [Pi.add_apply,Finset.sum_insert h]

theorem prod (s : Finset ι) (f : ι → Series) (e : ∀ i ∈ s, expandable (f i)) :
    expandable (fun N => ∏ i ∈ s, f i N) := by
  induction s using Finset.induction_on with
  | empty => simpa using (show expandable (fun _ => 1) from ⟨_,const 1⟩)
  | @insert i s h ih =>
    obtain ⟨c,a⟩ := e i (Finset.mem_insert_self _ _)
    obtain ⟨d,b⟩ := ih (fun j p => e j (Finset.mem_insert_of_mem p))
    refine ⟨_,PlanarRates.congr ?_ (mul a b)⟩
    filter_upwards with N
    rw [Pi.mul_apply,Finset.prod_insert h]

variable [DecidableEq ι] [Fintype ι]

def cumulant (m : Finset ι → Series) : Series :=
  fun N => joint (fun b => m b N)

theorem raw {m : Finset ι → Series} (e : ∀ b, b.Nonempty → expandable (m b)) :
    expandable (cumulant m) := by
  unfold cumulant joint
  refine sum (ι := Finpartition (Finset.univ : Finset ι)) Finset.univ (fun P N =>
    ((-1:ℝ)^(P.parts.card-1) * (P.parts.card-1).factorial) * ∏ b ∈ P.parts, m b N) ?_
  intro P _
  obtain ⟨c,a⟩ := prod P.parts m (fun b r => e b (P.nonempty_of_mem_parts r))
  exact ⟨_,scalar a ((-1:ℝ)^(P.parts.card-1) * (P.parts.card-1).factorial)⟩

theorem connected_iff (k : ℕ) {m : Finset ι → Series}
    (e : ∀ b, b.Nonempty → expandable (m b)) :
    expandable (scale k (cumulant m)) ↔ bounded (scale k (cumulant m)) := by
  obtain ⟨c,h⟩ := raw e
  exact ⟨fun ⟨_,a⟩ => of_limit (leading a),fun b => ⟨_,(bounded_iff h).mp b⟩⟩

end
end Theory.PlanarRates
