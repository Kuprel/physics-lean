import math.WilsonQuiet
import math.WilsonLadder

/-!
# From one slice to the next

Suppose that all functions of the matrices at the spatial links S grow at most like cⁿ under a
transport (`Ruled S`). Let e be a link of S which the transport does not use, let q be the
neighbour of e in the next slice, and let S contain the other spatial links of all plaquettes
around e except the one with q. Then the functions of S ∪ {q} have the same growth (`Limit.peel`).

Averaging over the link e does not change the growth, since e does not occur in the transport. It
turns b(z_e) into the heat kernel applied to b at the neighbour q, times a positive function of
the other links. By `onto` this gives all polynomials at q, hence all functions of (S ∖ e) ∪ {q}.
The average of any function of S ∪ {q} is such a function.
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open scoped InnerProductSpace
noncomputable section

/-! ## The step to the neighbour -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

omit [Extra] in
theorem rho_inv {x y : G} (h : R.ρ x = R.ρ y) : R.ρ x⁻¹ = R.ρ y⁻¹ := by
  calc R.ρ x⁻¹ = R.ρ x⁻¹ * (R.ρ y * R.ρ y⁻¹) := by
        rw [← map_mul,mul_inv_cancel,map_one,mul_one]
    _ = R.ρ x⁻¹ * (R.ρ x * R.ρ y⁻¹) := by rw [h]
    _ = R.ρ y⁻¹ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

omit [Extra] in
theorem trace_fiber {x y : G} (h : R.ρ x = R.ρ y) : R.trace x = R.trace y := by
  unfold Colour.trace
  rw [h]

theorem face_fiber (p : (Axis → ℤ) × Plane) {x y : Cell → G}
    (h : ∀ i ∈ (grid unit).links p, R.ρ (x i) = R.ρ (y i)) :
    R.trace ((grid unit).face p x) = R.trace ((grid unit).face p y) := by
  refine trace_fiber R ?_
  unfold Sides.face
  simp only [map_mul]
  rw [h _ (by simp [Sides.links]),h ((grid unit).b p) (by simp [Sides.links]),
    rho_inv R (h ((grid unit).c p) (by simp [Sides.links])),
    rho_inv R (h ((grid unit).d p) (by simp [Sides.links]))]

/-- The weight of the plaquettes around e other than p₀. -/
def rest (β : ℝ) (e : Cell) (p₀ : (Axis → ℤ) × Plane) (z : Cell → G) : ℝ :=
  -β * ∑ p ∈ (around unit e).erase p₀, (1 - R.trace ((grid unit).face p z))

theorem bond_rest (β : ℝ) {e : Cell} {p₀ : (Axis → ℤ) × Plane} (h : p₀ ∈ around unit e)
    (z : Cell → G) : bond R β e z =
      Real.exp (-β * (1 - R.trace ((grid unit).face p₀ z))) * Real.exp (rest R β e p₀ z) := by
  unfold bond rest
  rw [← Real.exp_add,← mul_add]
  exact congrArg (fun t => Real.exp (-β * t)) (Finset.add_sum_erase (around unit e)
    (fun p => 1 - R.trace ((grid unit).face p z)) h).symm

theorem rest_cont [IsTopologicalGroup G] (β : ℝ) (e : Cell) (p₀ : (Axis → ℤ) × Plane) :
    Continuous (rest R β e p₀) := by
  unfold rest
  refine continuous_const.mul (continuous_finsetSum _ fun p _ =>
    continuous_const.sub (R.cont_trace.comp ?_))
  unfold Sides.face
  fun_prop

/-- All functions of the matrices at the links S, times the vector M, grow at most like cⁿ. -/
def Ruled [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure (Cell → G)) [IsProbabilityMeasure P] (Λ : C(Cell → G,E →L[ℝ] E)) (r : ℕ) (c : ℝ)
    (M : E) (S : Finset Cell) : Prop :=
  ∀ g : C(Cell → G,ℝ), Thru R S g → Slow (pr P E) (Half E) (trans Λ r) c (times M g)

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r : ℕ} {Λ : C(Cell → G,E →L[ℝ] E)} {c : ℝ} {M : E}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
/-- A word in the letters at S ∪ {q} is a word at S times a word at q. -/
theorem word_link {S : Finset Cell} {q : Cell} {p : C(Cell → G,ℝ)}
    (hp : p ∈ Submonoid.closure (letters R (insert q S))) :
    ∃ γ : C(Cell → G,ℝ), Thru R S γ ∧ ∃ w ∈ Submonoid.closure (Set.range (toneMap R)),
      ∀ z, p z = γ z * w (z q) := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨e,he,k,rfl⟩ := hp
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨1,Thru.const (R := R) 1,toneMap R k,Submonoid.subset_closure ⟨k,rfl⟩,
        fun z => (one_mul _).symm⟩
    refine ⟨letter R e k,⟨(letter R e k).continuous,fun x y h => ?_⟩,1,Submonoid.one_mem _,
      fun z => (mul_one _).symm⟩
    change tone R k (x e) = tone R k (y e)
    rw [tone,tone,h e he]
  | one => exact ⟨1,Thru.const (R := R) 1,1,Submonoid.one_mem _,fun z => (mul_one _).symm⟩
  | mul p p' _ _ a b =>
    obtain ⟨γ,tγ,w,hw,e⟩ := a
    obtain ⟨γ',tγ',w',hw',e'⟩ := b
    refine ⟨γ*γ',(tγ.pair tγ').map (g := fun t : ℝ × ℝ => t.1 * t.2) (by fun_prop),w*w',
      Submonoid.mul_mem _ hw hw',fun z => ?_⟩
    rw [ContinuousMap.mul_apply,e,e']
    change _ = (γ z * γ' z) * (w (z q) * w' (z q))
    ring

/-- **The step from a link to its neighbour.** -/
theorem _root_.Theory.WilsonVacuum.Limit.peel [IsProbabilityMeasure P]
    (h : Limit R ν β P) (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ)
    {S : Finset Cell} (hS : ∀ i ∈ S, i.2 ≠ 0) {e q : Cell} (he : e ∈ S) (hq : q.2 ≠ 0)
    (ne : q ≠ e) (calm : Calm Λ (e.1 0)) {p₀ : (Axis → ℤ) × Plane} (h₀ : p₀ ∈ around unit e)
    (face : ∀ z : Cell → G, R.trace ((grid unit).face p₀ (quiet z)) = R.trace (z e * (z q)⁻¹))
    (near : ∀ p ∈ around unit e, p ≠ p₀ → ∀ i ∈ (grid unit).links p, i.2 ≠ 0 → i ∈ S)
    (s : Ruled R P Λ r c M S) : Ruled R P Λ r c M (insert q S) := by
  have es : e.2 ≠ 0 := hS e he
  let T := insert q (S.erase e)
  have Ts : ∀ i ∈ T, i.2 ≠ 0 := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hq
    exact hS i (Finset.mem_of_mem_erase hi)
  -- values at the links of S ∪ {q} after a change of the link e
  have val {x y : Cell → G} (k : ∀ i ∈ T, R.ρ (x i) = R.ρ (y i)) (u : G) :
      ∀ i ∈ insert q S, R.ρ (Function.update (quiet x) e u i) =
        R.ρ (Function.update (quiet y) e u i) := fun i hi => by
    by_cases g : i = e
    · subst g
      rw [Function.update_self,Function.update_self]
    have m : i ∈ T := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨g,hi⟩)
    rw [Function.update_of_ne g,Function.update_of_ne g,quiet_space _ (Ts i m),
      quiet_space _ (Ts i m),k i m]
  have calmq (x : Cell → G) (u : G) :
      quiet (Function.update (quiet x) e u) = Function.update (quiet x) e u := by
    rw [quiet_update _ es,quiet_quiet]
  have wall (x : Cell → G) (u : G) : bond R β e (Function.update (quiet x) e u) =
      Real.exp (-β * (1 - R.trace (u * (x q)⁻¹))) *
        Real.exp (rest R β e p₀ (Function.update (quiet x) e u)) := by
    have k := face (Function.update (quiet x) e u)
    rw [calmq,Function.update_self,Function.update_of_ne ne,quiet_space _ hq] at k
    rw [bond_rest R β h₀,k]
  have rst {x y : Cell → G} (k : ∀ i ∈ S, R.ρ (x i) = R.ρ (y i)) :
      rest R β e p₀ (quiet x) = rest R β e p₀ (quiet y) := by
    unfold rest
    refine congrArg (-β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hp
    rw [face_fiber R p fun i hi => ?_]
    by_cases t : i.2 = 0
    · rw [quiet_time _ t,quiet_time _ t]
    rw [quiet_space _ t,quiet_space _ t,k i (near p m n i hi t)]
  have wall_fiber {x y : Cell → G} (k : ∀ i ∈ T, R.ρ (x i) = R.ρ (y i)) (u : G) :
      bond R β e (Function.update (quiet x) e u) = bond R β e (Function.update (quiet y) e u) := by
    have a1 := rst (x := Function.update (quiet x) e u) (y := Function.update (quiet y) e u)
      fun i hi => val k u i (Finset.mem_insert_of_mem hi)
    have a2 : R.trace (u * (x q)⁻¹) = R.trace (u * (y q)⁻¹) := trace_fiber R (by
      rw [map_mul,map_mul,rho_inv R (k q (Finset.mem_insert_self _ _))])
    rw [calmq,calmq] at a1
    rw [wall,wall,a1,a2]
  -- the average of a function of S ∪ {q}
  have avg {g : C(Cell → G,ℝ)} (hg : Thru R (insert q S) g) :
      Thru R T fun z => heat R β ν e g (quiet z) := by
    refine ⟨(heat R β ν e g).continuous.comp quiet_cont,fun x y k => ?_⟩
    simp only [heat_apply,wall_fiber k,hg.fiber _ _ (val k _)]
  let quietMap : C(Cell → G,Cell → G) := ⟨quiet,quiet_cont⟩
  -- the mass of the weight
  have cm : Continuous fun z : Cell → G => ∫ u, bond R β e (Function.update (quiet z) e u) ∂ν :=
    (average_cont ν (f := fun (x : Cell → G) (u : G) => bond R β e (Function.update x e u))
      ((bond_cont R β e).comp (set_cont e))).comp quiet_cont
  let W : C(Cell → G,ℝ) := ⟨fun z => Real.exp (-β) /
      ∫ u, bond R β e (Function.update (quiet z) e u) ∂ν,
    continuous_const.div cm fun z => (heat_mass R β ν e (quiet z)).ne'⟩
  have tW : Thru R T W := ⟨W.continuous,fun x y k => by
    change Real.exp (-β) / ∫ u, bond R β e (Function.update (quiet x) e u) ∂ν =
      Real.exp (-β) / ∫ u, bond R β e (Function.update (quiet y) e u) ∂ν
    simp only [wall_fiber k]⟩
  have all : Ruled R P Λ r c M T := by
    intro g hg
    refine h.dense_slow hr a f tW (fun z => (div_pos (Real.exp_pos _)
      (heat_mass R β ν e (quiet z))).ne') (fun p hp => ?_) hg
    obtain ⟨γ,tγ,w,hw,ew⟩ := word_link hp
    obtain ⟨b,fb,eb⟩ := onto R ν hb hw
    let J : C(Cell → G,ℝ) := ⟨fun z => γ z * b (z e) * Real.exp (-rest R β e p₀ (quiet z)),
      (γ.continuous.mul (b.continuous.comp (continuous_apply e))).mul
        (((rest_cont R β e p₀).comp quiet_cont).neg.rexp)⟩
    have tJ : Thru R S J := ⟨J.continuous,fun x y k => by
      change γ x * b (x e) * Real.exp (-rest R β e p₀ (quiet x)) =
        γ y * b (y e) * Real.exp (-rest R β e p₀ (quiet y))
      rw [tγ.fiber x y fun i hi => k i (Finset.mem_of_mem_erase hi),fb _ _ (k e he),rst k]⟩
    have s1 := (h.heat_slow (c := c) (M := M) hr a f es calm tJ.sees).mpr (s J tJ)
    have eq (z : Cell → G) : (W * p) z = heat R β ν e J (quiet z) := by
      rw [ContinuousMap.mul_apply,ew,heat_apply]
      have i (u : G) : bond R β e (Function.update (quiet z) e u) *
          J (Function.update (quiet z) e u) =
            γ z * Real.exp (-β) * (b u * Real.exp (β * R.trace (u * (z q)⁻¹))) := by
        change _ * (γ (Function.update (quiet z) e u) * b (Function.update (quiet z) e u e) *
          Real.exp (-rest R β e p₀ (quiet (Function.update (quiet z) e u)))) = _
        have g1 : γ (Function.update (quiet z) e u) = γ z := tγ.fiber _ _ fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
            quiet_space _ (hS i (Finset.mem_of_mem_erase hi))]
        have g2 : Real.exp (rest R β e p₀ (Function.update (quiet z) e u)) *
            Real.exp (-rest R β e p₀ (Function.update (quiet z) e u)) = 1 := by
          rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
        have g3 : Real.exp (-β * (1 - R.trace (u * (z q)⁻¹))) =
            Real.exp (-β) * Real.exp (β * R.trace (u * (z q)⁻¹)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [wall,calmq,g1,Function.update_self,g3]
        linear_combination (Real.exp (-β) * Real.exp (β * R.trace (u * (z q)⁻¹)) * γ z * b u) * g2
      simp only [i]
      rw [integral_const_mul,← warm_apply,eb]
      change Real.exp (-β) / _ * _ = _
      ring
    exact h.quiet_congr hr a f (S := T) (φ := W*p) (ψ := heat R β ν e J)
      (fun x y k => congrArg₂ (· * ·) (tW.sees x y k)
        (adjoin_sees R (Submonoid.closure_le.mpr (Algebra.subset_adjoin (R := ℝ)
          (s := letters R T)) hp) x y k))
      (fun z => by rw [eq,quiet_quiet]) s1
  intro g hg
  have t := avg hg
  have s2 := all (⟨_,t.cont⟩ : C(Cell → G,ℝ)) ⟨t.cont,t.fiber⟩
  have u : Sees (insert q S ∪ nearby unit e) (heat R β ν e g) := heat_sees hg.sees e
  exact (h.heat_slow hr a f es calm hg.sees).mp (h.quiet_congr hr a f u
    (fun z => by
      change _ = heat R β ν e g (quiet (quiet z))
      rw [quiet_quiet]) s2)

end

end
end Theory.WilsonRail
