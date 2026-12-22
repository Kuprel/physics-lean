import math.GenusDetection

/-!
# Limits before connected subtraction

Only finitely many subfamilies occur for a fixed tuple of probes.
The cutoff limit of the joint cumulant can therefore be taken
before the period limit, in that order, using only the ordinary
moments of those subfamilies.
-/
namespace Theory.PlanarRates
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter Topology HaarGraph
open scoped Classical

abbrev Table := ℕ → ℕ → ℝ

variable {x y : Table} {a b : ℝ}

theorem box_unique (e : infiniteBox x a) (f : infiniteBox x b) : a = b := by
  obtain ⟨g,u,k⟩ := e
  obtain ⟨h,v,l⟩ := f
  have q : g =ᶠ[atTop] h := (u.and v).mono fun _ z => tendsto_nhds_unique z.1 z.2
  exact tendsto_nhds_unique (k.congr' q) l

theorem box_const (a : ℝ) : infiniteBox (fun _ _ => a) a :=
  ⟨fun _ => a,Eventually.of_forall (fun _ => tendsto_const_nhds),tendsto_const_nhds⟩

theorem box_add (e : infiniteBox x a) (f : infiniteBox y b) :
    infiniteBox (fun v k => x v k + y v k) (a+b) := by
  obtain ⟨g,u,k⟩ := e
  obtain ⟨h,v,l⟩ := f
  exact ⟨_,(u.and v).mono (fun _ z => z.1.add z.2),k.add l⟩

theorem box_mul (e : infiniteBox x a) (f : infiniteBox y b) :
    infiniteBox (fun v k => x v k * y v k) (a*b) := by
  obtain ⟨g,u,k⟩ := e
  obtain ⟨h,v,l⟩ := f
  exact ⟨_,(u.and v).mono (fun _ z => z.1.mul z.2),k.mul l⟩

variable {ι : Type*}

theorem box_sum (s : Finset ι) (x : ι → Table) (a : ι → ℝ)
    (e : ∀ i ∈ s, infiniteBox (x i) (a i)) :
    infiniteBox (fun v k => ∑ i ∈ s, x i v k) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using box_const 0
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact box_add (e i (Finset.mem_insert_self _ _)) (ih fun _ p => e _ (Finset.mem_insert_of_mem p))

theorem box_prod (s : Finset ι) (x : ι → Table) (a : ι → ℝ)
    (e : ∀ i ∈ s, infiniteBox (x i) (a i)) :
    infiniteBox (fun v k => ∏ i ∈ s, x i v k) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using box_const 1
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact box_mul (e i (Finset.mem_insert_self _ _)) (ih fun _ p => e _ (Finset.mem_insert_of_mem p))

variable [DecidableEq ι] [Fintype ι]

def finiteJoint (w : Finset ι → Table) : Table := fun v k => joint (fun b => w b v k)

theorem box_joint (w : Finset ι → Table) (m : Finset ι → ℝ)
    (e : ∀ b, b.Nonempty → infiniteBox (w b) (m b)) :
    infiniteBox (finiteJoint w) (joint m) := by
  let u (p : Finpartition (Finset.univ : Finset ι)) :=
    (-1:ℝ)^(p.parts.card-1) * (p.parts.card-1).factorial
  refine box_sum (ι := Finpartition (Finset.univ : Finset ι)) Finset.univ
    (fun p v k => u p * ∏ b ∈ p.parts, w b v k) (fun p => u p * ∏ b ∈ p.parts, m b) ?_
  intro p _
  exact box_mul (box_const _)
    (box_prod p.parts _ _ (fun b r => e b (p.nonempty_of_mem_parts r)))

end
end Theory.PlanarRates
