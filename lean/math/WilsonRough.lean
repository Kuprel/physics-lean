import math.WilsonComb
import math.WilsonCurrent

/-!
# Small functions of the plaquettes

A function of a configuration is flat of order k when it is at most a constant times the k-th
power of the total distance of finitely many plaquettes from the identity (`Flat`). Flat
functions of order k ≤ 4 have means of size b^(-k/2) in every infinite-volume limit, where
b = β/N (`Flat.mean`). The constant does not depend on β or on the limit.

The file also contains the expansion of a plaquette near the identity (`face_linear`), and the
flat functions which are needed later: the links in the gauge of the comb, the change of a link
from one time slice to the next, and the change of the comb.
-/

set_option autoImplicit false

namespace Theory.WilsonRough
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCurrent Theory.WilsonComb
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## Products near the identity -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

theorem norm_mul_one (g h : G) : ‖R.ρ (g * h) - 1‖ ≤ ‖R.ρ g - 1‖ + ‖R.ρ h - 1‖ := by
  simpa only [mul_one,map_one] using norm_mul_sub R g h 1 1

theorem norm_inv_one (g : G) : ‖R.ρ g⁻¹ - 1‖ = ‖R.ρ g - 1‖ := by
  simpa only [inv_one,map_one] using norm_inv_sub R g 1

theorem norm_conj_one (h g : G) : ‖R.ρ (h * g * h⁻¹) - 1‖ = ‖R.ρ g - 1‖ := by
  have e : R.ρ (h * g * h⁻¹) - 1 = R.ρ h * (R.ρ g - 1) * R.ρ h⁻¹ := by
    rw [mul_sub,sub_mul,mul_one,← map_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]
  rw [e,norm_right,norm_left]

theorem norm_sub_one_le (g : G) : ‖R.ρ g - 1‖ ≤ 2 * √(Fintype.card N) := by
  have a := norm_sub_le (R.ρ g) (R.ρ 1)
  rw [norm_rho,norm_rho,map_one] at a
  linarith only [a]

theorem mul_linear (g h : G) :
    ‖R.ρ (g * h) - 1 - ((R.ρ g - 1) + (R.ρ h - 1))‖ ≤ ‖R.ρ g - 1‖ * ‖R.ρ h - 1‖ := by
  have e : R.ρ (g * h) - 1 - ((R.ρ g - 1) + (R.ρ h - 1)) = (R.ρ g - 1) * (R.ρ h - 1) := by
    rw [map_mul]
    noncomm_ring
  rw [e]
  exact norm_mul_le _ _

theorem inv_square (g : G) :
    R.ρ g⁻¹ - 1 + (R.ρ g - 1) = -((R.ρ g - 1)ᴴ * (R.ρ g - 1)) := by
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,mul_sub,star_mul_self,R.unitary]
  noncomm_ring

theorem inv_linear (g : G) : ‖R.ρ g⁻¹ - 1 + (R.ρ g - 1)‖ ≤ ‖R.ρ g - 1‖^2 := by
  rw [inv_square,norm_neg,sq]
  refine (norm_mul_le _ _).trans_eq ?_
  rw [Matrix.frobenius_norm_conjTranspose]

/-- The product around a plaquette is linear up to a quadratic error. -/
theorem face_linear (a b c d : G) :
    ‖R.ρ (a * (b * (c⁻¹ * d⁻¹))) - 1 -
        ((R.ρ a - 1) + (R.ρ b - 1) - (R.ρ c - 1) - (R.ρ d - 1))‖ ≤
      (‖R.ρ a - 1‖ + ‖R.ρ b - 1‖ + ‖R.ρ c - 1‖ + ‖R.ρ d - 1‖)^2 := by
  have e1 := mul_linear R a (b * (c⁻¹ * d⁻¹))
  have e2 := mul_linear R b (c⁻¹ * d⁻¹)
  have e3 := mul_linear R c⁻¹ d⁻¹
  have e4 := inv_linear R c
  have e5 := inv_linear R d
  have n1 := norm_mul_one R b (c⁻¹ * d⁻¹)
  have n2 := norm_mul_one R c⁻¹ d⁻¹
  rw [norm_inv_one,norm_inv_one] at n2 e3
  have s : R.ρ (a * (b * (c⁻¹ * d⁻¹))) - 1 -
      ((R.ρ a - 1) + (R.ρ b - 1) - (R.ρ c - 1) - (R.ρ d - 1)) =
      (R.ρ (a * (b * (c⁻¹ * d⁻¹))) - 1 - ((R.ρ a - 1) + (R.ρ (b * (c⁻¹ * d⁻¹)) - 1))) +
      ((R.ρ (b * (c⁻¹ * d⁻¹)) - 1 - ((R.ρ b - 1) + (R.ρ (c⁻¹ * d⁻¹) - 1))) +
      ((R.ρ (c⁻¹ * d⁻¹) - 1 - ((R.ρ c⁻¹ - 1) + (R.ρ d⁻¹ - 1))) +
      ((R.ρ c⁻¹ - 1 + (R.ρ c - 1)) + (R.ρ d⁻¹ - 1 + (R.ρ d - 1))))) := by abel
  rw [s]
  refine (norm_add_le _ _).trans ((add_le_add e1 ((norm_add_le _ _).trans (add_le_add e2
    ((norm_add_le _ _).trans (add_le_add e3 ((norm_add_le _ _).trans
      (add_le_add e4 e5))))))).trans ?_)
  have a0 := norm_nonneg (R.ρ a - 1)
  have b0 := norm_nonneg (R.ρ b - 1)
  have c0 := norm_nonneg (R.ρ c - 1)
  have d0 := norm_nonneg (R.ρ d - 1)
  have p1 := mul_le_mul_of_nonneg_left (n1.trans (add_le_add le_rfl n2)) a0
  have p2 := mul_le_mul_of_nonneg_left n2 b0
  nlinarith only [p1,p2,mul_nonneg a0 b0,mul_nonneg a0 c0,mul_nonneg a0 d0,mul_nonneg b0 c0,
    mul_nonneg b0 d0,mul_nonneg c0 d0,sq_nonneg ‖R.ρ a - 1‖,sq_nonneg ‖R.ρ b - 1‖]

/-- Two conjugates of an element near the identity. -/
theorem conj_close (h k g : G) : ‖R.ρ (h * g * h⁻¹) - R.ρ (k * g * k⁻¹)‖ ≤
    2 * (‖R.ρ h - R.ρ k‖ * ‖R.ρ g - 1‖) := by
  have e : R.ρ (h * g * h⁻¹) - R.ρ (k * g * k⁻¹) =
      (R.ρ h - R.ρ k) * (R.ρ g - 1) * R.ρ h⁻¹ +
        R.ρ k * ((R.ρ g - 1) * (R.ρ h⁻¹ - R.ρ k⁻¹)) := by
    have a : R.ρ h * R.ρ h⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    have b : R.ρ k * R.ρ k⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    have s : (R.ρ h - R.ρ k) * (R.ρ g - 1) * R.ρ h⁻¹ +
        R.ρ k * ((R.ρ g - 1) * (R.ρ h⁻¹ - R.ρ k⁻¹)) = R.ρ h * R.ρ g * R.ρ h⁻¹ -
          R.ρ k * R.ρ g * R.ρ k⁻¹ - R.ρ h * R.ρ h⁻¹ + R.ρ k * R.ρ k⁻¹ := by noncomm_ring
    rw [s,a,b,map_mul,map_mul,map_mul,map_mul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_right,norm_left]
  have a := norm_mul_le (R.ρ h - R.ρ k) (R.ρ g - 1)
  have b := norm_mul_le (R.ρ g - 1) (R.ρ h⁻¹ - R.ρ k⁻¹)
  rw [norm_inv_sub] at b
  linarith only [a,b]

/-- The same matrix read in two frames. -/
theorem frame_close (g g' h h' : G) (M : Matrix N N ℂ) :
    ‖R.ρ g * M * (R.ρ h)ᴴ - R.ρ g' * M * (R.ρ h')ᴴ‖ ≤
      (‖R.ρ g - R.ρ g'‖ + ‖R.ρ h - R.ρ h'‖) * ‖M‖ := by
  have e : R.ρ g * M * (R.ρ h)ᴴ - R.ρ g' * M * (R.ρ h')ᴴ =
      (R.ρ g - R.ρ g') * M * (R.ρ h)ᴴ + R.ρ g' * (M * (R.ρ h - R.ρ h')ᴴ) := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [WilsonFrobenius.norm_star,norm_left]
  have a := norm_mul_le (R.ρ g - R.ρ g') M
  have b := norm_mul_le M (R.ρ h - R.ρ h')ᴴ
  rw [Matrix.frobenius_norm_conjTranspose] at b
  linarith only [a,b]

end

/-! ## Plaquettes and their links -/

section

/-- The four links of a plaquette, in the order in which they are multiplied. -/
def edge (p : (Axis → ℤ) × Plane) : Fin 4 → Cell :=
  ![(p.1,p.2.val.1),(p.1 + unit p.2.val.1,p.2.val.2),(p.1 + unit p.2.val.2,p.2.val.1),
    (p.1,p.2.val.2)]

/-- The sum of a function of the links around a plaquette. -/
def curl {A : Type} [AddCommGroup A] (δ : Cell → A) (p : (Axis → ℤ) × Plane) : A :=
  δ (edge p 0) + δ (edge p 1) - δ (edge p 2) - δ (edge p 3)

theorem face_edge {G : Type} [Group G] (p : (Axis → ℤ) × Plane) (x : Cell → G) :
    (grid unit).face p x =
      x (edge p 0) * (x (edge p 1) * ((x (edge p 2))⁻¹ * (x (edge p 3))⁻¹)) := rfl

end

/-! ## Flat functions -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype N]
  [DecidableEq N] (R : Colour G N)

theorem rough_cont (B : Finset ((Axis → ℤ) × Plane)) : Continuous (rough (G := G) R B) := by
  have := R.cont
  refine continuous_finsetSum _ fun p _ => ?_
  have := face_cont (G := G) p
  fun_prop

omit [IsTopologicalGroup G] in
theorem rough_le (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) :
    rough R B x ≤ B.card * (2 * √(Fintype.card N)) := by
  refine (Finset.sum_le_card_nsmul B _ _ fun p _ => norm_sub_one_le R _).trans_eq ?_
  rw [nsmul_eq_mul]

/-- F is at most a constant times the k-th power of the distance of finitely many plaquettes from
the identity. -/
def Flat (k : ℕ) (F : (Cell → G) → ℝ) : Prop :=
  ∃ (B : Finset ((Axis → ℤ) × Plane)) (C : ℝ), 0 ≤ C ∧ ∀ x, |F x| ≤ C * rough R B x ^ k

variable {R} {k l : ℕ} {F E : (Cell → G) → ℝ}

omit [IsTopologicalGroup G] in
theorem Flat.mono (h : Flat R k F) (le : ∀ x, |E x| ≤ F x) : Flat R k E := by
  obtain ⟨B,C,hC,u⟩ := h
  exact ⟨B,C,hC,fun x => (le x).trans ((le_abs_self _).trans (u x))⟩

omit [IsTopologicalGroup G] in
theorem Flat.zero : Flat R k fun _ : Cell → G => 0 := ⟨∅,0,le_rfl,by simp⟩

omit [IsTopologicalGroup G] in
theorem Flat.add (h : Flat R k F) (h' : Flat R k E) : Flat R k fun x => F x + E x := by
  classical
  obtain ⟨B,C,hC,u⟩ := h
  obtain ⟨B',C',hC',u'⟩ := h'
  refine ⟨B ∪ B',C + C',add_nonneg hC hC',fun x => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  refine add_le_add ((u x).trans (mul_le_mul_of_nonneg_left ?_ hC))
    ((u' x).trans (mul_le_mul_of_nonneg_left ?_ hC'))
  · exact pow_le_pow_left₀ (rough_nonneg R B x) (rough_mono R Finset.subset_union_left x) k
  exact pow_le_pow_left₀ (rough_nonneg R B' x) (rough_mono R Finset.subset_union_right x) k

omit [IsTopologicalGroup G] in
theorem Flat.const_mul (h : Flat R k F) (c : ℝ) : Flat R k fun x => c * F x := by
  obtain ⟨B,C,hC,u⟩ := h
  refine ⟨B,|c| * C,by positivity,fun x => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u x) (abs_nonneg c)

omit [IsTopologicalGroup G] in
theorem Flat.sum {ι : Type} (s : Finset ι) {F : ι → (Cell → G) → ℝ}
    (h : ∀ i ∈ s, Flat R k (F i)) : Flat R k fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Flat.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [IsTopologicalGroup G] in
theorem Flat.mul (h : Flat R k F) (h' : Flat R l E) : Flat R (k+l) fun x => F x * E x := by
  classical
  obtain ⟨B,C,hC,u⟩ := h
  obtain ⟨B',C',hC',u'⟩ := h'
  refine ⟨B ∪ B',C * C',mul_nonneg hC hC',fun x => ?_⟩
  have a := (u x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rough_nonneg R B x)
    (rough_mono R (Finset.subset_union_left (s₂ := B')) x) k) hC)
  have b := (u' x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rough_nonneg R B' x)
    (rough_mono R (Finset.subset_union_right (s₁ := B)) x) l) hC')
  rw [abs_mul,pow_add]
  refine (mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq (by ring)

omit [IsTopologicalGroup G] in
theorem Flat.sq (h : Flat R 1 F) : Flat R 2 fun x => F x ^ 2 :=
  (h.mul h).mono fun x => by rw [abs_of_nonneg (sq_nonneg _),pow_two]

omit [IsTopologicalGroup G] in
theorem Flat.lower (h : Flat R (k+1) F) : Flat R k F := by
  obtain ⟨B,C,hC,u⟩ := h
  refine ⟨B,C * (B.card * (2 * √(Fintype.card N))),by positivity,fun x => (u x).trans ?_⟩
  rw [pow_succ,mul_assoc,mul_comm (_ ^ k)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (rough_le R B x) ?_) hC
  exact pow_nonneg (rough_nonneg R B x) k

/-! ## The functions which are used -/

omit [IsTopologicalGroup G] in
theorem flat_face (p : (Axis → ℤ) × Plane) :
    Flat R 1 fun x : Cell → G => ‖R.ρ ((grid unit).face p x) - 1‖ :=
  ⟨{p},1,zero_le_one,fun x => by simp [rough]⟩

omit [IsTopologicalGroup G] in
theorem flat_fix (e : Cell) : Flat R 1 fun x : Cell → G => ‖R.ρ (fix x e) - 1‖ := by
  obtain ⟨B,C,hC,u⟩ := fix_small (R := R) e
  exact ⟨B,C,hC,fun x => by rw [abs_norm,pow_one]; exact u x⟩

omit [IsTopologicalGroup G] in
/-- The change of a link from one time slice to the next is a plaquette. -/
theorem flat_far {e : Cell} (h : Base e) :
    Flat R 1 fun x : Cell → G => ‖R.ρ (far x e) - R.ρ (x e)‖ := by
  refine (flat_face (e.1,plaq e)).mono fun x => ?_
  rw [abs_norm,far_face h.2,norm_ratio]

omit [IsTopologicalGroup G] in
theorem flat_next (p : (Axis → ℤ) × Plane) :
    Flat R 1 fun x : Cell → G => ‖R.ρ ((grid unit).face p (far x)) - 1‖ := by
  refine (flat_face (p.1 + unit 0,p.2)).mono fun x => ?_
  rw [abs_norm,far,face_regauge,norm_conj_one,← face_shift (unit 0) p.1 p.2]

theorem flat_comb {v : Axis → ℤ} (h : v 0 = 0) :
    Flat R 1 fun x : Cell → G => ‖R.ρ (comb (far x) v) - R.ρ (comb x v)‖ := by
  obtain ⟨s,C,hs,-,u⟩ := (comb_base (R := R) h).tame
  refine ((Flat.sum s fun e he => flat_far (R := R) (hs e he)).const_mul C).mono fun x => ?_
  rw [abs_norm]
  exact u _ _

end

/-! ## Means of flat functions -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The fourth moment of finitely many plaquettes. -/
theorem _root_.Theory.WilsonVacuum.Limit.rough_fourth (h : Limit R ν β P) (hb : 0 < β)
    (B : Finset ((Axis → ℤ) × Plane)) : (β / Fintype.card N)^2 * ∫ x, rough R B x ^ 4 ∂P ≤
      (B.card : ℝ)^4 * (48 * (Module.finrank ℝ (Matrix N N ℂ) : ℝ)^2) := by
  have := h.prob
  have cρ := R.cont
  have cf (p : (Axis → ℤ) × Plane) := face_cont (G := G) p
  have cr := rough_cont (G := G) R B
  have a (x : Cell → G) : rough R B x ^ 4 ≤
      (B.card : ℝ)^3 * ∑ p ∈ B, ‖R.ρ ((grid unit).face p x) - 1‖^4 := by
    have s := sq_sum_le_card_mul_sum_sq (s := B)
      (f := fun p => ‖R.ρ ((grid unit).face p x) - 1‖)
    have t := sq_sum_le_card_mul_sum_sq (s := B)
      (f := fun p => ‖R.ρ ((grid unit).face p x) - 1‖^2)
    have c0 : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
    have s0 : 0 ≤ ∑ p ∈ B, ‖R.ρ ((grid unit).face p x) - 1‖^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc rough R B x ^ 4 = (rough R B x ^ 2)^2 := by ring
      _ ≤ (B.card * ∑ p ∈ B, ‖R.ρ ((grid unit).face p x) - 1‖^2)^2 :=
        pow_le_pow_left₀ (sq_nonneg _) s 2
      _ = (B.card : ℝ)^2 * (∑ p ∈ B, ‖R.ρ ((grid unit).face p x) - 1‖^2)^2 := by ring
      _ ≤ (B.card : ℝ)^2 * (B.card * ∑ p ∈ B, (‖R.ρ ((grid unit).face p x) - 1‖^2)^2) :=
        mul_le_mul_of_nonneg_left t (sq_nonneg _)
      _ = _ := by
        rw [← mul_assoc,← pow_succ]
        congr 1
        exact Finset.sum_congr rfl fun p _ => by ring
  have i := integral_mono (cont_int (P := P) (cr.pow 4)) (cont_int (P := P) (f := fun x =>
    (B.card : ℝ)^3 * ∑ p ∈ B, ‖R.ρ ((grid unit).face p x) - 1‖^4) (by fun_prop)) a
  rw [integral_const_mul,integral_finsetSum _ fun p _ => cont_int (by
    have := cf p
    fun_prop)] at i
  have j := Finset.sum_le_card_nsmul B _ _ fun p _ => h.quartic_face hb p
  rw [← Finset.mul_sum,nsmul_eq_mul] at j
  have k := mul_le_mul_of_nonneg_left i (sq_nonneg (β / Fintype.card N))
  have l := mul_le_mul_of_nonneg_left j (show (0:ℝ) ≤ (B.card : ℝ)^3 by positivity)
  calc _ ≤ _ := k
    _ = (B.card : ℝ)^3 * ((β / Fintype.card N)^2 *
        ∑ p ∈ B, ∫ x, ‖R.ρ ((grid unit).face p x) - 1‖^4 ∂P) := by ring
    _ ≤ _ := l
    _ = _ := by ring

theorem pow_le_four {u : ℝ} (h : 0 ≤ u) {k : ℕ} (hk : k ≤ 4) : u^k ≤ 1 + u^4 := by
  rcases le_total u 1 with a | a
  · exact (pow_le_one₀ h a).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ a hk).trans (le_add_of_nonneg_left zero_le_one)

/-- **Flat functions of order k ≤ 4 have means of size b^(-k/2).** -/
theorem Flat.mean {k : ℕ} (hk : k ≤ 4) {F : (Cell → G) → ℝ} (f : Flat R k F)
    (c : Continuous F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (P : Measure (Cell → G)), 0 < β →
      Limit R ν β P → √(β / Fintype.card N)^k * ∫ x, |F x| ∂P ≤ C := by
  obtain ⟨B,C,hC,u⟩ := f
  refine ⟨C * (1 + (B.card : ℝ)^4 * (48 * (Module.finrank ℝ (Matrix N N ℂ) : ℝ)^2)),
    by positivity,fun β P hb h => ?_⟩
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set b := β / Fintype.card N with hbd
  have b0 : 0 < b := div_pos hb n0
  have cr := rough_cont (G := G) R B
  have four := h.rough_fourth hb B
  rw [← hbd] at four
  have s4 : √b^4 = b^2 := by
    calc √b^4 = (√b^2)^2 := by ring
      _ = b^2 := by rw [Real.sq_sqrt b0.le]
  have a : ∫ x, |F x| ∂P ≤ C * ∫ x, rough R B x ^ k ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (cont_int c.abs) (cont_int (by fun_prop)) u
  have d : √b^k * ∫ x, rough R B x ^ k ∂P ≤ 1 + b^2 * ∫ x, rough R B x ^ 4 ∂P := by
    rw [← integral_const_mul,← s4,← integral_const_mul]
    have e : (1:ℝ) + ∫ x, √b^4 * rough R B x ^ 4 ∂P = ∫ x, (1 + √b^4 * rough R B x ^ 4) ∂P := by
      rw [integral_add (integrable_const _) (cont_int (by fun_prop)),integral_const,
        probReal_univ,one_smul]
    rw [e]
    refine integral_mono (cont_int (by fun_prop)) (cont_int (by fun_prop)) fun x => ?_
    have := pow_le_four (mul_nonneg (Real.sqrt_nonneg b) (rough_nonneg R B x)) hk
    simpa only [mul_pow] using this
  calc √b^k * ∫ x, |F x| ∂P ≤ √b^k * (C * ∫ x, rough R B x ^ k ∂P) :=
        mul_le_mul_of_nonneg_left a (pow_nonneg (Real.sqrt_nonneg b) k)
    _ = C * (√b^k * ∫ x, rough R B x ^ k ∂P) := by ring
    _ ≤ C * (1 + (B.card : ℝ)^4 * (48 * (Module.finrank ℝ (Matrix N N ℂ) : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (d.trans (add_le_add le_rfl four)) hC

end

end
end Theory.WilsonRough
