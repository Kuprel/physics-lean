import math.WilsonSandwich

/-!
# The seminorm of the reflected form

`amp B x` is the square root of B(x,x) for a semidefinite form B. A transport Λ in a slab whose
values have norm at most c is bounded by c in this seminorm (`Limit.amp_trans`), whether Λ is
mirror symmetric or not. For a symmetric transport by U(θ₀z) X U(z)* on the functions of the
slices 0 and 1, any exponential bound of the pairings of the products of U is a bound of the
operator (`Limit.amp_sand`).
-/

set_option autoImplicit false

namespace Theory.WilsonFrames
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {W : Submodule ℝ V}
  {Z : V →ₗ[ℝ] V}

/-- The seminorm of a semidefinite form. -/
def amp (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) : ℝ := √(B x x)

theorem amp_nonneg (x : V) : 0 ≤ amp B x := Real.sqrt_nonneg _

theorem amp_sq (pos : ∀ x ∈ W, 0 ≤ B x x) {x : V} (hx : x ∈ W) : amp B x ^ 2 = B x x :=
  Real.sq_sqrt (pos x hx)

theorem amp_zero : amp B 0 = 0 := by simp [amp]

theorem amp_smul (c : ℝ) (x : V) : amp B (c • x) = |c| * amp B x := by
  have e : B (c • x) (c • x) = c^2 * B x x := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  rw [amp,e,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs]
  rfl

theorem amp_pair (symm : ∀ x y, B x y = B y x) (pos : ∀ x ∈ W, 0 ≤ B x x) {x y : V} (hx : x ∈ W)
    (hy : y ∈ W) : |B x y| ≤ amp B x * amp B y := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (amp_nonneg _) (amp_nonneg _))
  rw [mul_pow,amp_sq pos hx,amp_sq pos hy]
  exact schwarz (symm _ _) pos hx hy

theorem amp_add (symm : ∀ x y, B x y = B y x) (pos : ∀ x ∈ W, 0 ≤ B x x) {x y : V} (hx : x ∈ W)
    (hy : y ∈ W) : amp B (x+y) ≤ amp B x + amp B y := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (amp_nonneg _) (amp_nonneg _),?_⟩
  have a := (abs_le.mp (amp_pair symm pos hx hy)).2
  have b := amp_sq pos hx
  have c := amp_sq pos hy
  simp only [map_add,LinearMap.add_apply]
  rw [symm y x]
  linarith only [a,b,c]

theorem amp_sum (symm : ∀ x y, B x y = B y x) (pos : ∀ x ∈ W, 0 ≤ B x x) {I : Type*}
    (s : Finset I) {f : I → V} (hf : ∀ i ∈ s, f i ∈ W) :
    amp B (∑ i ∈ s, f i) ≤ ∑ i ∈ s, amp B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [amp_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have a : ∀ j ∈ s, f j ∈ W := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (amp_add symm pos (hf i (Finset.mem_insert_self i s)) (W.sum_mem a)).trans
      (add_le_add_right (ih a) _)

theorem amp_le_of_sq {x y : V} {c : ℝ} (hc : 0 ≤ c) (h : B x x ≤ c^2 * B y y) :
    amp B x ≤ c * amp B y := by
  rw [amp,amp,← Real.sqrt_sq hc,← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt h

end
end Theory.WilsonFrames

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open scoped InnerProductSpace Matrix
noncomputable section

/-! ## Bounded transports -/

section
variable [Extra] {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The links of a slab of length r, which the reflection of the slab maps to itself. -/
def Slab (r : ℕ) (S : Finset Cell) : Prop :=
  ∀ e ∈ S, 0 ≤ e.1 1 ∧ 0 ≤ (moved (ahead r) (facing e)).1 1

/-- The map of the reflected slab. -/
def mirrored (Λ : C(Cell → G,E →L[ℝ] E)) (r : ℕ) : C(Cell → G,E →L[ℝ] E) :=
  ⟨fun z => (Λ (reflectAlong 1 (shift (ahead r) z))).adjoint,
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp
      (Λ.continuous.comp ((along_cont 1).comp (shift_cont _)))⟩

omit [IsTopologicalGroup G] in
omit [TopologicalSpace G] in
theorem shift_mirror' (r : ℕ) (z : Cell → G) :
    reflectAlong 1 (shift (ahead r) (reflectAlong 1 (shift (ahead r) z))) = z := by
  rw [shift_mirror,along_along]

theorem mirrored_faces (Λ : C(Cell → G,E →L[ℝ] E)) (r : ℕ) : Faces r Λ (mirrored Λ r) :=
  fun _ _ _ => (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem faces_mirrored (Λ : C(Cell → G,E →L[ℝ] E)) (r : ℕ) : Faces r (mirrored Λ r) Λ :=
  fun z x y => by
    change ⟪(Λ (reflectAlong 1 (shift (ahead r) (reflectAlong 1 (shift (ahead r) z))))).adjoint x,
      y⟫_ℝ = _
    rw [shift_mirror',ContinuousLinearMap.adjoint_inner_left]

theorem mirrored_ahead {Λ : C(Cell → G,E →L[ℝ] E)} {r : ℕ} {S : Finset Cell} (hS : Slab r S)
    (u : Sees S Λ) : Ahead (mirrored Λ r) := by
  classical
  refine ⟨S.image fun e => moved (ahead r) (facing e),fun e he => ?_,fun x y k => ?_⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact (hS i hi).2
  refine congrArg (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)) (u _ _ fun e he => ?_)
  rw [mirror_apply,mirror_apply]
  have q := k _ (Finset.mem_image_of_mem (fun e => moved (ahead r) (facing e)) he)
  change (if _ then (x (moved (ahead r) (facing e)))⁻¹ else x (moved (ahead r) (facing e))) =
    if _ then (y (moved (ahead r) (facing e)))⁻¹ else y (moved (ahead r) (facing e))
  rw [q]

omit [Group G] [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
theorem slab_ahead {Λ : C(Cell → G,E →L[ℝ] E)} {r : ℕ} {S : Finset Cell} (hS : Slab r S)
    (u : Sees S Λ) : Ahead Λ := ⟨S,fun e he => (hS e he).1,u⟩

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r : ℕ} {Λ : C(Cell → G,E →L[ℝ] E)}

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N] [FiniteDimensional ℝ E] in
omit [CompactSpace G] in
theorem trans_bound {c : ℝ} (hc : 0 ≤ c) (b : ∀ z, ‖Λ z‖ ≤ c) {ψ : C(Cell → G,E)} {C : ℝ}
    (hψ : ∀ z, ‖ψ z‖ ≤ C) (z : Cell → G) : ‖trans Λ r ψ z‖ ≤ c * C :=
  ((Λ z).le_opNorm _).trans (mul_le_mul (b z) (hψ _) (norm_nonneg _) hc)

/-- The transport forth and back. -/
def square (Λ : C(Cell → G,E →L[ℝ] E)) (r : ℕ) : C(Cell → G,E) →ₗ[ℝ] C(Cell → G,E) :=
  trans (mirrored Λ r) r ∘ₗ trans Λ r

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  in
theorem square_apply (ψ : C(Cell → G,E)) :
    square Λ r ψ = trans (mirrored Λ r) r (trans Λ r ψ) := rfl

omit [Nonempty N] in
theorem _root_.Theory.WilsonVacuum.Limit.square_adj [IsProbabilityMeasure P]
    (h : Limit R ν β P) (x y : C(Cell → G,E)) :
    pr P E (square Λ r x) y = pr P E x (square Λ r y) := by
  have e1 := h.pr_trans (faces_mirrored Λ r) (trans Λ r x) y
  have e2 := h.pr_trans (mirrored_faces Λ r) x (trans Λ r y)
  rw [square_apply,square_apply,e1,e2]

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  in
theorem square_keep {S : Finset Cell} (hS : Slab r S) (u : Sees S Λ) {x : C(Cell → G,E)}
    (hx : x ∈ Half E) : square Λ r x ∈ Half E := by
  have a := (slab_ahead hS u).keep (r := r) hx
  have b := (mirrored_ahead hS u).keep (r := r) a
  rw [square_apply]
  exact b

omit [Nonempty N] in
theorem _root_.Theory.WilsonVacuum.Limit.square_frame [IsProbabilityMeasure P]
    (h : Limit R ν β P) {S : Finset Cell} (hS : Slab r S) (u : Sees S Λ) :
    Frame (pr P E) (Half E) (square Λ r) where
  symm := h.pr_symm
  pos _ hx := h.pr_pos hx
  keep _ hx := square_keep hS u hx
  adj := h.square_adj

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem square_bound {c : ℝ} (hc : 0 ≤ c) (b : ∀ z, ‖Λ z‖ ≤ c) (ψ : C(Cell → G,E)) (n : ℕ)
    (z : Cell → G) : ‖((square Λ r)^n) ψ z‖ ≤ (c^2)^n * ‖ψ‖ := by
  have b' (z) : ‖mirrored Λ r z‖ ≤ c :=
    (LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)) _).trans_le
      (b _)
  induction n generalizing z with
  | zero => simpa using ψ.norm_coe_le_norm z
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,square_apply]
    refine (trans_bound hc b' (trans_bound hc b ih) z).trans_eq ?_
    ring

omit [FiniteDimensional ℝ E] in
omit [T2Space G] in
theorem pr_bound [IsProbabilityMeasure P] {φ : C(Cell → G,E)} {C : ℝ} (b : ∀ z, ‖φ z‖ ≤ C) :
    pr P E φ φ ≤ C^2 := by
  rw [pr_apply]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have q := norm_integral_le_of_norm_le_const (μ := P.map axial)
    (f := fun z => ⟪φ (reflectAlong 1 z),φ z⟫_ℝ) (C := C*C)
    (Eventually.of_forall fun z => (norm_inner_le_norm _ _).trans
      (mul_le_mul (b _) (b z) (norm_nonneg _) ((norm_nonneg _).trans (b z))))
  rwa [probReal_univ,mul_one,← sq] at q

omit [Nonempty N] in
/-- **A transport with values of norm at most c is bounded by c.** -/
theorem _root_.Theory.WilsonVacuum.Limit.amp_trans [IsProbabilityMeasure P] (h : Limit R ν β P)
    {S : Finset Cell} (hS : Slab r S) (u : Sees S Λ) {c : ℝ} (hc : 0 ≤ c) (b : ∀ z, ‖Λ z‖ ≤ c)
    {ψ : C(Cell → G,E)} (hψ : ψ ∈ Half E) :
    amp (pr P E) (trans Λ r ψ) ≤ c * amp (pr P E) ψ := by
  have F := h.square_frame (E := E) hS u
  have rate := F.rate (c := c^2) (K := ‖ψ‖^2) hψ (Eventually.of_forall fun n =>
    (pr_bound (square_bound hc b ψ n)).trans_eq (by ring))
  have e : pr P E (trans Λ r ψ) (trans Λ r ψ) = pr P E ψ (square Λ r ψ) := by
    rw [square_apply,h.pr_trans (mirrored_faces Λ r)]
  have s := amp_pair F.symm F.pos hψ (F.keep _ hψ)
  have t : amp (pr P E) (square Λ r ψ) ≤ c^2 * amp (pr P E) ψ := amp_le_of_sq (sq_nonneg c) rate
  refine amp_le_of_sq hc ?_
  rw [e]
  refine ((le_abs_self _).trans s).trans ?_
  refine (mul_le_mul_of_nonneg_left t (amp_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← sq,amp_sq F.pos hψ]

/-- The functions of the matrices of the spatial links in the slices 0 and 1 with nonnegative
coordinate along the axis 1. -/
def Pair (R : Colour G N) (E : Type) [NormedAddCommGroup E] (ψ : (Cell → G) → E) : Prop :=
  ∃ S : Finset Cell, (∀ e ∈ S, e.2 ≠ 0 ∧ (e.1 0 = 0 ∨ e.1 0 = 1) ∧ 0 ≤ e.1 1) ∧ Thru R S ψ

theorem _root_.Theory.WilsonVacuum.Limit.amp_sand [IsProbabilityMeasure P] {I : Type} [Fintype I]
    [DecidableEq I] (h : Limit R ν β P) (hb : 0 < β) (hr : 1 ≤ r)
    {U : (Cell → G) → Matrix I I ℂ} (cU : Continuous U) (lU : Late U)
    {Λ : C(Cell → G,Frob I →L[ℝ] Frob I)} (e : ∀ z, Λ z = sand (U (fold z)) (U z)) (a : Ahead Λ)
    (f : Faces r Λ Λ) {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    (b : ∀ᶠ n in atTop, ∫ z, ⟪ofMat (stack U r (2*n) (fold z)),ofMat (stack U r (2*n) z)⟫_ℝ
      ∂P.map axial ≤ K * s^(2*n)) {ψ : C(Cell → G,Frob I)} (hψ : Pair R (Frob I) ψ) :
    amp (pr P (Frob I)) (trans Λ r ψ) ≤ s * amp (pr P (Frob I)) ψ := by
  obtain ⟨S,hS,t⟩ := hψ
  have F := h.frame a f
  have k : (fun z => sand (U (fold z)) (U z)) = Λ := funext fun z => (e z).symm
  have sp (i j : I) (x : ℂ) : Split P Λ r s (ofMat (Matrix.single i j x)) := by
    have := h.split_sand (c := s) hb.le cU lU cU lU hK hK b b (sq s).symm i j x
    rwa [k] at this
  have slow := h.slow_matrix a f (c := s) (S := S) (fun i j x g hg =>
    h.seed hb hr a f (sp i j x) (fun e he => ⟨(hS e he).1,(hS e he).2.1⟩) hg) t
  exact amp_le_of_sq hs (slow.bound F ⟨S,fun e he => (hS e he).2.2,t.sees⟩)

end

end
end Theory.WilsonRail
