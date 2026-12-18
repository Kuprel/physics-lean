import math.JointReadings
import physics.OperationalFaces
import physics.OrderedLaboratories

namespace Theory.JointReadings
noncomputable section
open Set ModelOperations StateFromTests WeightedTables

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)
    {S B T U : Type*} (E : Experiment S B O.states T U)

/-- The local binary records belonging to this particular experiment. -/
structure Records where
  table : T → U → W →ₗ[ℝ] Matrix Outcome Outcome ℂ
  a3 : ∀ e f, Axioms.A3 O (table e f)
  observed : ∀ e f (z : O.states) i, (table e f z.val i i).re = cell e f i (data E z)

variable (R : Records O E)

include R in
theorem grouped (e : T) (f : U) (b : Outcome → ℝ) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∃ q ∈ O.effects, ∀ z : O.states, q z.val = ∑ i, b i * cell e f i (data E z) := by
  obtain ⟨q,hq,read⟩ := R.a3 e f b hb
  exact ⟨q,hq,fun z => by rw [read _ z.property]; simp only [R.observed]⟩

section Chart
variable [Nonempty T] [Nonempty U]
include R

theorem entry (i : Option T) (j : Option U) :
    ∃ q ∈ O.effects, ∀ z : O.states, q z.val = data E z i j := by
  obtain ⟨a⟩ := ‹Nonempty T›
  obtain ⟨b⟩ := ‹Nonempty U›
  let flag (u : Outcome) : ℝ :=
    if (i.isSome → u.1 = true) ∧ (j.isSome → u.2 = true) then 1 else 0
  obtain ⟨q,hq,eq⟩ := grouped O E R (i.getD a) (j.getD b) flag
    (by intro k; unfold flag; split <;> simp)
  refine ⟨q,hq,fun z => ?_⟩
  rw [eq,Fintype.sum_prod_type]
  cases i <;> cases j <;> simp [flag,cell,atTest,total]

/-- The chart itself, including the constant coordinate, is obtained
by grouping binary laboratory records. -/
theorem chart :
    ∃ C : W →ₗ[ℝ] Joint T U, (∀ z : O.states, C z.val = data E z) ∧
      C '' O.states = range (data E) ∧
      ∀ i j, (atTest i j).comp C ∈ O.effects := by
  choose q hq eq using entry O E R
  let C := LinearMap.pi (fun i => LinearMap.pi (q i))
  have read (z : O.states) : C z.val = data E z := funext fun i => funext fun j => eq i j z
  refine ⟨C,read,?_,hq⟩
  ext t
  exact ⟨by rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,(read _).symm⟩,
    by rintro ⟨z,rfl⟩; exact ⟨_,z.property,read z⟩⟩

theorem faithful (a9 : Axioms.A11 E) :
    ∃ C : W →ₗ[ℝ] Joint T U, BijOn C O.states (range (data E)) ∧
      ∀ z : O.states, C z.val = data E z := by
  obtain ⟨C,read,same,_⟩ := chart O E R
  have inj : InjOn C O.states := by
    intro x hx y hy eq
    exact congrArg Subtype.val (tomography E a9
      ((read ⟨x,hx⟩).symm.trans (eq.trans (read ⟨y,hy⟩))))
  exact ⟨C,same ▸ inj.bijOn_image,read⟩
end Chart

include R in
theorem mix [Nonempty T] [Nonempty U] (a1 : Axioms.A1 O) :
    Axioms.A1 (tables O E) := by
  obtain ⟨C,_,same,_⟩ := chart O E R
  change Convex ℝ (range (data E))
  rw [← same]
  exact Convex.linear_image a1 C

theorem sequential (a2 : Axioms.A2 O) : Axioms.A2 (tables O E) := by
  rintro f ⟨u,hu,act⟩ q ⟨e,he,eq⟩
  refine ⟨_,a2 u hu e he,fun z => ?_⟩
  obtain ⟨y,hy,move⟩ := act z
  exact (congrArg q move).trans ((eq y).trans (congrArg e hy))

include R in
theorem recordable (e : T) (f : U) : Axioms.A3 (tables O E) (record e f) := by
  intro b hb
  obtain ⟨q,hq,eq⟩ := grouped O E R e f b hb
  let g := ∑ i, b i • cell e f i
  refine ⟨g,⟨q,hq,fun z => ?_⟩,fun z _ => ?_⟩
  · simp [g,LinearMap.sum_apply,eq]
  · simp [g,LinearMap.sum_apply,WeightedTables.diagonal]

include R in
/-- H029 also holds for the original laboratory test chosen by A3. -/
theorem disagreement (e : T) (f : U) :
    ∃ q ∈ (tables O E).effects, (∀ p ∈ cone (range (data E)),
      q p = OperationalFaces.mismatch e f p) ∧
      ∃ r ∈ O.effects, ∀ z : O.states, r z.val = OperationalFaces.mismatch e f (data E z) := by
  obtain ⟨q,hq,eq⟩ := OperationalFaces.disagreement E (tables O E) rfl e f
    (recordable O E R e f)
  obtain ⟨r,hr,same⟩ := hq
  exact ⟨q,⟨r,hr,same⟩,eq,r,hr,fun z => (same z).symm.trans
    (eq _ ((units E _).mpr (mem_range_self z)).1)⟩
end
end Theory.JointReadings
