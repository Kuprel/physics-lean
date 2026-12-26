import math.WilsonForce
import math.WilsonFar

/-!
# A trial state for the transport of a loom

Every site h of the cross section is joined to a corner by a fixed route, the mast of h. The trial
state has the parts

  v(h,h') = ρ(mast h at the time 0)* ρ(mast h' at the time 1).

It is a function of the spatial links in the slices 0 and 1 (`trial_pair`), and the reflection of the
axis 1 keeps it (`trial_mirror`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonTension
open Theory.WilsonStrongCoupling Theory.WilsonCharge Theory.WilsonFar
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## Distances in the axial gauge -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- F is a holonomy from the site p to the site q. -/
def Covers (F : (Cell → G) → G) (p q : Axis → ℤ) : Prop :=
  ∀ (g : (Axis → ℤ) → G) x, F (regauge g x) = g p * F x * (g q)⁻¹

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Covers.shift {F : (Cell → G) → G} {p q : Axis → ℤ} (h : Covers F p q) (a : Axis → ℤ) :
    Covers (fun x => F (shift a x)) (p + a) (q + a) := fun g x => by
  dsimp only
  rw [shift_regauge',h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Covers.mul {F K : (Cell → G) → G} {p q s : Axis → ℤ} (h : Covers F p q)
    (k : Covers K q s) : Covers (fun x => F x * K x) p s := fun g x => by
  dsimp only
  rw [h,k]
  group

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Covers.inv {F : (Cell → G) → G} {p q : Axis → ℤ} (h : Covers F p q) :
    Covers (fun x => (F x)⁻¹) q p := fun g x => by
  dsimp only
  rw [h]
  group

omit [CompactSpace G] [T2Space G] [Nonempty N] in
/-- Holonomies between the same sites have the same distance in the axial gauge. -/
theorem far_axial {F K : (Cell → G) → G} {p q : Axis → ℤ} (hF : Covers F p q)
    (hK : Covers K p q) (cF : Continuous F) (cK : Continuous K) :
    far R (P.map axial) F K = far R P F K := by
  unfold far root
  congr 1
  rw [axial_mean (f := fun x => ‖R.ρ (F x) - R.ρ (K x)‖^2)
    (((R.cont.comp cF).sub (R.cont.comp cK)).norm.pow 2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [axial]
  rw [hF,hK]
  simp only [map_mul]
  rw [← sub_mul,← mul_sub,norm_right,norm_left]

omit [Nonempty N] in
theorem far_shift (h : Limit R ν β P) (a : Axis → ℤ) {F K : (Cell → G) → G} (cF : Continuous F)
    (cK : Continuous K) : far R P (fun x => F (shift a x)) (fun x => K (shift a x)) = far R P F K := by
  unfold far root
  congr 1
  exact mean_real (h.translate a) (f := fun x => ‖R.ρ (F x) - R.ρ (K x)‖^2)
    (((R.cont.comp cF).sub (R.cont.comp cK)).norm.pow 2)

/-- A straight route in two neighbouring time slices. -/
theorem far_ladder (h : Limit R ν β P) (hb : 0 ≤ β) (o : Axis → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    far R (P.map axial) (path 1 o r) (fun x => path 1 o r (shift (unit 0) x)) ≤
      √(2*Fintype.card N) * √(lack R P r r) := by
  have cp := path_cont (G := G) 1 o r
  have cs := shift_cont (G := G) (unit 0)
  have e : far R (P.map axial) (path 1 o r) (fun x => path 1 o r (shift (unit 0) x)) =
      far R P (fun x => path 1 o r (axial x)) (fun x => path 1 o r (shift (unit 0) (axial x))) := by
    unfold far root
    congr 1
    exact axial_mean (f := fun x => ‖R.ρ (path 1 o r x) - R.ρ (path 1 o r (shift (unit 0) x))‖^2)
      (((R.cont.comp cp).sub (R.cont.comp (cp.comp cs))).norm.pow 2)
  rw [e]
  refine (far_loop h (a := 1) (j := 0) (Ne.symm WilsonMidplane.apart) o 1 r fun x =>
    ⟨line x o,?_⟩).trans_le (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (lack_mono h hb hr le_rfl)) (Real.sqrt_nonneg _))
  rw [← loop_regauge]
  change _ = loop 1 0 o 1 r (axial x)
  rw [loop,path_time,path_time,path_shift,one_smul,mul_one,inv_one,mul_one]

end

/-! ## The trial state -/

section
variable [Extra] {G Λ Ω N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] {r : ℕ}
  (T : Loom G Λ Ω r) (mast : Λ → List Step)

/-- The holonomy of a part of the trial state. -/
def crew (h h' : Λ) (z : Cell → G) : G :=
  (hol (mast h) z)⁻¹ * hol (mast h') (shift (unit 0) z)

/-- The matrix of the trial state. -/
def trialMat (R : Colour G N) (z : Cell → G) : Matrix (Λ × N) (Λ × N) ℂ :=
  Matrix.of fun a b => R.ρ (crew mast a.1 b.1 z) a.2 b.2

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] in
theorem crew_cont (h h' : Λ) : Continuous (crew (G := G) mast h h') :=
  (hol_cont (G := G) (mast h)).inv.mul ((hol_cont (mast h')).comp (shift_cont (unit 0)))

omit [Nonempty N] in
omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] in
theorem trial_cont : Continuous (trialMat (Λ := Λ) mast R) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact ((continuous_apply b.2).comp (continuous_apply a.2)).comp
    (R.cont.comp (crew_cont mast a.1 b.1))

/-- The trial state. -/
def trial (R : Colour G N) : C(Cell → G,Frob (Λ × N)) :=
  ⟨fun z => ofMat (trialMat mast R z),ofMat_cont.comp (trial_cont mast)⟩

omit [Nonempty N] in
omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty Λ] in
theorem part_trial (h h' : Λ) (z : Cell → G) :
    part h h' (trial mast R z) = ofMat (R.ρ (crew mast h h' z)) := rfl

omit [Nonempty N] in
omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty Λ] in
theorem trial_ext {x y : Cell → G}
    (e : ∀ h h', R.ρ (crew mast h h' x) = R.ρ (crew mast h h' y)) :
    trial (Λ := Λ) mast R x = trial mast R y := by
  refine congrArg ofMat (Matrix.ext fun a b => ?_)
  exact congrFun (congrFun (e a.1 b.1) a.2) b.2

/-- The masts consist of links in the slice 0 at x₁ = 0 which do not point along the axis 1. -/
def Upright (mast : Λ → List Step) : Prop :=
  ∀ h, ∀ a ∈ mast h, a.1.1 0 = 0 ∧ a.1.2 ≠ 0 ∧ a.1.2 ≠ 1 ∧ a.1.1 1 = 0

variable {mast}

omit [Nonempty N] in
omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty Λ] in
theorem trial_pair (flat : Upright mast) : Pair R (Frob (Λ × N)) (trial mast R) := by
  classical
  let E : Finset Cell := Finset.univ.biUnion fun h => ((mast h).map Prod.fst).toFinset
  have mem {h : Λ} {e : Cell} (he : e ∈ (mast h).map Prod.fst) : e ∈ E := Finset.mem_biUnion.mpr
    ⟨h,Finset.mem_univ _,List.mem_toFinset.mpr he⟩
  have hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0 ∧ e.1 1 = 0 := fun e he => by
    obtain ⟨h,_,q⟩ := Finset.mem_biUnion.mp he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp q)
    obtain ⟨x,y,_,w⟩ := flat h a ha
    exact ⟨x,y,w⟩
  refine ⟨E ∪ E.image (moved (unit 0)),fun e he => ?_,(trial mast R).continuous,fun x y s => ?_⟩
  · rcases Finset.mem_union.mp he with q | q
    · obtain ⟨a,b,c⟩ := hE e q
      exact ⟨b,Or.inl a,c.ge⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp q
    obtain ⟨a,b,c⟩ := hE i hi
    refine ⟨b,Or.inr ?_,?_⟩
    · change i.1 0 + (unit 0 : Axis → ℤ) 0 = 1
      simp [a,unit]
    change 0 ≤ i.1 1 + (unit 0 : Axis → ℤ) 1
    rw [unit_side,add_zero,c]
  have k (l : List Step) (x y : Cell → G) (e : ∀ i ∈ l.map Prod.fst, R.ρ (x i) = R.ρ (y i)) :
      R.ρ (hol l x) = R.ρ (hol l y) := by
    rw [hol_word,hol_word]
    exact word_congr e
  refine trial_ext mast fun h h' => ?_
  rw [crew,crew,map_mul,map_mul,R.unitary,R.unitary,
    k (mast h) x y fun a ha => s _ (Finset.mem_union_left _ (mem ha)),
    k (mast h') (shift (unit 0) x) (shift (unit 0) y) fun a ha =>
      s _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (moved (unit 0)) (mem ha)))]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] in
theorem mast_mirror (flat : Upright mast) (h : Λ) (z : Cell → G) :
    hol (mast h) (reflectAlong 1 z) = hol (mast h) z := by
  refine hol_congr fun a ha => ?_
  obtain ⟨_,_,b,c⟩ := flat h a ha
  rw [mirror_apply,ite_eq_right b]
  refine congrArg z (Prod.ext (funext fun i => ?_) rfl)
  by_cases q : i = 1
  · subst q
    simp [facing,b,c]
  simp only [facing,Function.update_of_ne q]

omit [Nonempty N] in
omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty Λ] in
/-- The reflection of the axis 1 keeps the trial state. -/
theorem trial_mirror (flat : Upright mast) (z : Cell → G) :
    trial mast R (reflectAlong 1 z) = trial mast R z := by
  refine trial_ext mast fun h h' => ?_
  have e : shift (unit 0) (reflectAlong 1 z) = reflectAlong 1 (shift (unit 0) z) := by
    have k := lift_mirror 0 z
    rwa [shift_zero,shift_zero] at k
  rw [crew,crew,e,mast_mirror flat,mast_mirror flat]

omit [Nonempty N] in
omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty Λ] in
theorem trial_norm (z : Cell → G) :
    ‖trial mast R z‖^2 = (Fintype.card Λ : ℝ)^2 * Fintype.card N := by
  rw [norm_parts]
  have e (h h' : Λ) : ‖part h h' (trial mast R z)‖^2 = Fintype.card N := by
    rw [part_trial]
    exact norm_sq R (crew mast h h' z)
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end

end
end Theory.WilsonLoom
