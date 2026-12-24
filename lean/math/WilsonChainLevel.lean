import math.WilsonOneSide
import math.WilsonFineLine
import math.WilsonFoldChain
/-!
# A sum of differences along an axis gains by reflection, with constants which do not depend on the number of colours

Let g and w be two families of lines of length ℓ along the axis c. The sum of 2m+1 consecutive differences g - w,
carried to one site by the products of the lines w, is smaller than 2m+1 times one difference by the factor
1 - 1/(8·2^n) in the normalised norm of level n, up to terms of the second order (`Limit.chain_fine`).

The identities are those of the module `WilsonFoldChain`. The sum around the site 0 is E - θE up to errors and
three terms (`fold_split`), where E is a sum on the right side and θ is the reflection, and `Limit.fold_fine` gives the
gain. The errors are products of two small matrices (`level_swap`, `level_skew`), so they cost one level.
-/

set_option autoImplicit false

namespace Theory.WilsonChainLevel
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonField Theory.WilsonMesh Theory.WilsonKnit Theory.WilsonFat Theory.WilsonFoldChain
open Theory.TraceMatrix Theory.WilsonLevel
open scoped Matrix BigOperators
noncomputable section

section
variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]

/-! ## Matrices -/

/-- The matrix D between two paths changes little if the common first piece of the paths is changed from a to b. -/
theorem level_swap (q : ℕ) (a b u v : Uni N) (D : Matrix N N ℂ) :
    level q (((b * u : Uni N) : Matrix N N ℂ) * D * ((b * v : Uni N) : Matrix N N ℂ)ᴴ -
      ((a * u : Uni N) : Matrix N N ℂ) * D * ((a * v : Uni N) : Matrix N N ℂ)ᴴ) ≤
      2 * (level (q+1) ((a : Matrix N N ℂ) - (b : Matrix N N ℂ)) * level (q+1) D) := by
  let K : Matrix N N ℂ := (u : Matrix N N ℂ) * D * (v : Matrix N N ℂ)ᴴ
  let d : Matrix N N ℂ := (b : Matrix N N ℂ) - (a : Matrix N N ℂ)
  have k : level (q+1) K = level (q+1) D := by rw [level_mul_star,level_uni_mul]
  have e : ((b * u : Uni N) : Matrix N N ℂ) * D * ((b * v : Uni N) : Matrix N N ℂ)ᴴ -
      ((a * u : Uni N) : Matrix N N ℂ) * D * ((a * v : Uni N) : Matrix N N ℂ)ᴴ =
      d * K * (b : Matrix N N ℂ)ᴴ + (a : Matrix N N ℂ) * (K * dᴴ) := by
    simp only [K,d,Submonoid.coe_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub]
    noncomm_ring
  have n1 : level q (d * K * (b : Matrix N N ℂ)ᴴ) ≤ level (q+1) d * level (q+1) D := by
    rw [level_mul_star,← k]
    exact level_mul q _ _
  have n2 : level q ((a : Matrix N N ℂ) * (K * dᴴ)) ≤ level (q+1) D * level (q+1) d := by
    rw [level_uni_mul,← k,← level_star (q+1) d]
    exact level_mul q _ _
  rw [e,level_sub_rev (q+1) (a : Matrix N N ℂ)]
  refine (level_add q _ _).trans ?_
  linarith only [n1,n2]

/-- A unitary matrix minus 1 is skew up to a square. -/
theorem level_skew (q : ℕ) (u : Uni N) : level q (((u : Matrix N N ℂ) - 1) + ((u : Matrix N N ℂ) - 1)ᴴ) ≤
    level (q+1) ((u : Matrix N N ℂ) - 1)^2 := by
  have e : ((u : Matrix N N ℂ) - 1) + ((u : Matrix N N ℂ) - 1)ᴴ =
      -(((u : Matrix N N ℂ) - 1) * ((u : Matrix N N ℂ) - 1)ᴴ) := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,mul_sub,coe_mul_star]
    noncomm_ring
  rw [e,level_neg,pow_two]
  exact (level_mul q _ _).trans_eq (by rw [level_star])

/-! ## The carried differences -/

variable [Extra]

section
variable (q : ℕ) (g w : (Cell → Uni N) → (Axis → ℤ) → Uni N) (c : Axis) (ℓ : ℤ) (y : Cell → Uni N)

theorem level_haul (j : ℤ) : level q (haul g w c ℓ y j) = level q (lag g w c ℓ y j) := by
  rw [haul,level_mul_star,level_uni_mul]

/-- The carried difference is skew up to a square. -/
theorem level_haul_skew (j : ℤ) :
    level q (haul g w c ℓ y j + (haul g w c ℓ y j)ᴴ) ≤ level (q+1) (lag g w c ℓ y j)^2 := by
  have e : haul g w c ℓ y j = ((rail w c ℓ y j * g y ((j*ℓ) • unit c) *
      (rail w c ℓ y (j+1))⁻¹ : Uni N) : Matrix N N ℂ) - 1 := by
    rw [haul,lag,mul_sub,sub_mul,← Submonoid.coe_mul _ _ (w y _),← rail_succ,coe_mul_star]
    simp only [Submonoid.coe_mul,WilsonCayley.coe_inv]
  rw [← level_haul,e]
  exact level_skew q _

/-- The sum from the site -mℓ e_c has the norm of the sum which is carried to the site 0. -/
theorem level_tow (m n : ℕ) : level q (tow g w c ℓ y ((-(m:ℤ)*ℓ) • unit c) n) =
    level q (∑ i ∈ range n, haul g w c ℓ y ((i:ℤ) - (m:ℤ))) := by
  have a : tow g w c ℓ y ((-(m:ℤ)*ℓ) • unit c) n =
      (rail w c ℓ y (-m) : Matrix N N ℂ)ᴴ * (∑ i ∈ range n, haul g w c ℓ y ((i:ℤ) - (m:ℤ))) *
        (rail w c ℓ y (-m) : Matrix N N ℂ) := by
    rw [tow,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have e : (-(m:ℤ)*ℓ) • (unit c : Axis → ℤ) + ((i:ℤ)*ℓ) • unit c =
        (((i:ℤ) - m)*ℓ) • unit c := by module
    rw [relay_rail,relay_rail,e,haul,lag,Submonoid.coe_mul,Submonoid.coe_mul,WilsonCayley.coe_inv,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      show ((i+1 : ℕ) : ℤ) - (m:ℤ) = (i:ℤ) - m + 1 by push_cast; ring]
    simp only [Matrix.mul_assoc]
  rw [a,level_mul_uni,level_star_mul]

theorem level_twig (a : Uni N) (i : ℕ) : level q (twig g w c ℓ y a i) = level q (lag g w c ℓ y (i+1)) := by
  rw [twig,level_mul_star,level_uni_mul]

/-- The change of the first piece of the path. -/
theorem level_twig_sub (a : Uni N) (i : ℕ) : level q (haul g w c ℓ y ((i:ℤ)+1) - twig g w c ℓ y a i) ≤
    2 * (level (q+1) ((a : Matrix N N ℂ) - (w y 0 : Matrix N N ℂ)) * level (q+1) (lag g w c ℓ y ((i:ℤ)+1))) := by
  rw [haul_twig]
  exact level_swap q _ _ _ _ _

end

/-! ## The bound -/

variable {g w : (Cell → Uni N) → (Axis → ℤ) → Uni N} {c : Axis} {ℓ r : ℤ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {R : Colour G N}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [Nonempty N] in
/-- By translation the difference has the same bound at all sites. -/
theorem lag_fine (h : Limit R ν β P) (hg : Beam c ℓ r g) (hw : Beam c ℓ r w) {q : ℕ} {δ : ℝ}
    (s : Fine P q (fun x => (g (field R x) 0 : Matrix N N ℂ) - (w (field R x) 0 : Matrix N N ℂ)) δ) (j : ℤ) :
    Fine P q (fun x => lag g w c ℓ (field R x) j) δ :=
  (s.comp (WilsonInfinite.shift_cont _) (h.translate ((j*ℓ) • unit c))).of_eq fun x => by
    rw [field_shift,hg.move,hw.move,zero_add,lag]

/-- The bound for the sum around the site 0. -/
theorem haul_fine (h : Limit R ν β P) (r0 : 0 ≤ r) (hr : 2*r < ℓ)
    {t : (Cell → Uni N) → (Axis → ℤ) → Uni N} (hg : Beam c ℓ r g) (hw : Beam c ℓ r w)
    (ht : Cone c ℓ t) {n q : ℕ} {δ δ' ω : ℝ}
    (h1 : Fine P q (fun x => (g (field R x) 0 : Matrix N N ℂ) - (w (field R x) 0 : Matrix N N ℂ)) δ)
    (h2 : Fine P (q+1) (fun x => (g (field R x) 0 : Matrix N N ℂ) - (w (field R x) 0 : Matrix N N ℂ)) δ')
    (h3 : Fine P (q+1) (fun x => (t (field R x) 0 : Matrix N N ℂ) - (w (field R x) 0 : Matrix N N ℂ)) ω) :
    Fine P q (fun x => ∑ i ∈ range (2*(n+1)+1), haul g w c ℓ (field R x) ((i:ℤ) - ((n+1 : ℕ) : ℤ)))
      ((2 - 1/2^(q+1)) * (n*δ) + (n*(2*(ω*δ')) + n*(2*(ω*δ'))) + n*δ'^2 + (δ+δ+δ)) := by
  have := h.prob
  have cf := field_cont (G := G) R
  have cH (j : ℤ) : Continuous fun x : Cell → G => haul g w c ℓ (field R x) j :=
    (haul_cont c ℓ hg.cont hw.cont j).comp cf
  have cT (i : ℕ) : Continuous fun x : Cell → G => twig g w c ℓ (field R x) (t (field R x) 0) i :=
    (twig_cont c ℓ hg.cont hw.cont (ht.cont 0) i).comp cf
  have sH (j : ℤ) : Fine P q (fun x => haul g w c ℓ (field R x) j) δ :=
    (lag_fine h hg hw h1 j).of_level_eq (cH j) fun x => level_haul _ _ _ _ _ _ _
  have sE : Fine P q (fun x => ∑ i ∈ range n, twig g w c ℓ (field R x) (t (field R x) 0) i) (n*δ) := by
    have a := Fine.sum (a := fun _ => δ) (s := range n) fun i _ =>
      (lag_fine h hg hw h1 ((i:ℤ)+1)).of_level_eq (cT i) fun x => level_twig _ _ _ _ _ _ _ _
    simpa only [sum_const,card_range,nsmul_eq_mul] using a
  -- the gain by reflection
  have sF := h.fold_fine c (needs_sum (twig_needs R r0 hr hg hw ht) n) sE
  -- the change of the path on the right side
  have sK : Fine P q (fun x => ∑ i ∈ range n, (haul g w c ℓ (field R x) ((i:ℤ)+1) -
      twig g w c ℓ (field R x) (t (field R x) 0) i)) (n*(2*(ω*δ'))) := by
    have a := Fine.sum (a := fun _ => 2*(ω*δ')) (s := range n) fun i _ =>
      Fine.of_small ((cH _).sub (cT i))
        ((h3.small.mul_level (lag_fine h hg hw h2 ((i:ℤ)+1)).small).const_mul zero_le_two)
        fun x => level_twig_sub _ _ _ _ _ _ _ _
    simpa only [Pi.sub_apply,sum_const,card_range,nsmul_eq_mul] using a
  -- the squares
  have sQ : Fine P q (fun x => ∑ i ∈ range n, (haul g w c ℓ (field R x) ((i:ℤ)+1) +
      (haul g w c ℓ (field R x) ((i:ℤ)+1))ᴴ)) (n*δ'^2) := by
    have a := Fine.sum (a := fun _ => δ'^2) (s := range n) fun i _ =>
      Fine.of_small ((cH _).add (cH _).matrix_conjTranspose) (lag_fine h hg hw h2 ((i:ℤ)+1)).small.sq_level
        fun x => level_haul_skew _ _ _ _ _ _ _
    simpa only [Pi.add_apply,sum_const,card_range,nsmul_eq_mul] using a
  have θ := h.along_law c
  have cθ := WilsonAxial.along_cont (G := G) c
  refine (((sF.add (sK.sub (sK.comp cθ θ))).add (sQ.comp cθ θ)).add
    (((sH (-1)).add (sH 0)).add (sH ((n:ℤ)+1)))).of_eq fun x => ?_
  rw [fold_split hg hw (fun y => t y 0) n (field R x)]
  simp only [field_reflect]

omit [Extra] in
/-- For n ≥ 2 the three terms without a gain are absorbed. -/
theorem level_number {n : ℕ} (q : ℕ) (hn : 2 ≤ n) {δ δ' ω : ℝ} (d0 : 0 ≤ δ) (d1 : 0 ≤ δ') (o0 : 0 ≤ ω) :
    (2 - 1/2^(q+1)) * (n*δ) + (n*(2*(ω*δ')) + n*(2*(ω*δ'))) + n*δ'^2 + (δ+δ+δ) ≤
      (2*((n+1 : ℕ) : ℝ)+1) * (1 - 1/(8*2^q)) * δ + 8*(2*((n+1 : ℕ) : ℝ)+1) * (ω*δ' + δ'^2) := by
  have a := fold_number hn (Nat.one_le_two_pow (n := q)) d0 d1 o0
  rw [Nat.cast_pow,Nat.cast_ofNat] at a
  rwa [show (2:ℝ)^(q+1) = 2*2^q by ring]

end

/-- **The gain by reflection.** The sum of 2m+1 consecutive differences g - w, carried to the site X along the
lines w, is at most (2m+1)(1 - 1/(8·2^n)) δ in the norm of level n, up to 8(2m+1)(ω δ' + δ'²). Here δ and δ' are the
bounds for one difference in the levels n and n+1, and ω is the bound for t - w in the level n+1, where t is a path
on one side. -/
theorem _root_.Theory.WilsonVacuum.Limit.chain_fine [Extra] {G N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} (h : Limit R ν β P) {c : Axis} {ℓ r : ℤ} (r0 : 0 ≤ r)
    (hr : 2*r < ℓ) {g w t : (Cell → Uni N) → (Axis → ℤ) → Uni N} (hg : Beam c ℓ r g) (hw : Beam c ℓ r w)
    (ht : Cone c ℓ t) {m : ℕ} (hm : 3 ≤ m) {n : ℕ} {δ δ' ω : ℝ}
    (h1 : Fine P n (fun x => (g (field R x) 0 : Matrix N N ℂ) - (w (field R x) 0 : Matrix N N ℂ)) δ)
    (h2 : Fine P (n+1) (fun x => (g (field R x) 0 : Matrix N N ℂ) - (w (field R x) 0 : Matrix N N ℂ)) δ')
    (h3 : Fine P (n+1) (fun x => (t (field R x) 0 : Matrix N N ℂ) - (w (field R x) 0 : Matrix N N ℂ)) ω)
    (X : Axis → ℤ) :
    Fine P n (fun x => ∑ i ∈ range (2*m+1), (relay w c ℓ (field R x) X i : Matrix N N ℂ) *
        ((g (field R x) (X + ((i:ℤ)*ℓ) • unit c) : Matrix N N ℂ) -
          (w (field R x) (X + ((i:ℤ)*ℓ) • unit c) : Matrix N N ℂ)) *
        (relay w c ℓ (field R x) X (i+1) : Matrix N N ℂ)ᴴ)
      ((2*m+1) * (1 - 1/(8*2^n)) * δ + 8*(2*m+1) * (ω*δ' + δ'^2)) := by
  have := h.prob
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  let Y : Axis → ℤ := (-((j+1 : ℕ) : ℤ)*ℓ) • unit c
  have a := (haul_fine h r0 hr hg hw ht (n := j) h1 h2 h3).mono
    (level_number n (by omega) h1.nonneg h2.nonneg h3.nonneg)
  have b := a.of_level_eq (F := fun x => tow g w c ℓ (field R x) Y (2*(j+1)+1))
    ((tow_cont c ℓ hg.cont hw.cont Y _).comp (field_cont R))
    fun x => level_tow n g w c ℓ (field R x) (j+1) _
  refine (b.comp (WilsonInfinite.shift_cont _) (h.translate (X - Y))).of_eq fun x => ?_
  rw [field_shift,tow_shift _ _ _ _ _ _ _ hg.move hw.move,add_sub_cancel]
  rfl

end
end Theory.WilsonChainLevel
