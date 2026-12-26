import CheckSlabs
import math.WilsonGluing
import math.WilsonChain

/-!
# Rectangular Wilson partition integrals

The cube case agrees exactly with the public plaquette action and Haar
law. Slice the rectangle in any of the four directions. The slice
space uses extra independent coordinates so it can stay fixed when
the length normal to the slice varies. A surjective homomorphism
assembles the full field and preserves Haar probability.

Inverting the links normal to a slice gives a self-adjoint kernel.
Its periodic product gives the partition integral. The resulting
pressure and doubling inequalities hold at every real coupling.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology YangMills
noncomputable section

namespace Rectangle
open WilsonBootstrap WilsonChain WilsonPurity ComplexConjugate
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {x y : Shape} {i : Axis}

/-- Here a shape records the actual lengths in lattice units.
The argument of the bootstrap will count pairs of slices. -/
abbrev Vertex (x : Shape) := (j : Axis) → ZMod (x j).val
abbrev Field (g : GaugeGroup) (x : Shape) := Vertex x × Axis → g.image
abbrev Plane (x : Shape) (i : Axis) := {p : Vertex x // p i = 0}
abbrev haar (x : Shape) (ν : Measure g.image) : Measure (Field g x) :=
  Measure.pi fun _ => ν

def traceFace (U : Field g x) (p : Vertex x) (j k : Axis) :=
  (colour g).trace (U (p,j) * (U (p + Pi.single j 1,k) *
    ((U (p + Pi.single k 1,j))⁻¹ * (U (p,k))⁻¹)))

theorem swap_face (U : Field g x) (p : Vertex x) (j k : Axis) :
    traceFace U p j k = traceFace U p k j := by
  unfold traceFace
  rw [← (colour g).inverse]
  simp only [mul_inv_rev,inv_inv,mul_assoc]

def energy (U : Field g x) :=
  ∑ p : Vertex x × Directions, (1 - traceFace U p.1 p.2.val.1 p.2.val.2)

def integralZ (ν : Measure g.image) (β : ℝ) (x : Shape) : ℝ :=
  ∫ U, Real.exp (-β * energy U) ∂haar x ν

theorem energy_cont (g : GaugeGroup) (x : Shape) :
    Continuous (energy (g := g) (x := x)) := by
  unfold energy
  apply continuous_finsetSum
  intro p _
  exact continuous_const.sub ((colour g).cont_trace.comp (by fun_prop))

theorem positive (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ) (x : Shape) :
    0 < integralZ ν β x := by
  let W : C(Field g x,ℝ) :=
    ⟨fun U => Real.exp (-β * energy U), (continuous_const.mul (energy_cont g x)).rexp⟩
  exact WilsonResampling.partition_pos (haar x ν) W (fun _ => Real.exp_pos _)

theorem square (ν : Measure g.image) (β : ℝ) (l : ℕ+) :
    integralZ ν β (cube l) = Mirror.partition l ν β := by
  have e (U : Configuration g l) : energy (x := cube l) U = wilsonEnergy U :=
    (Mirror.energy U).symm
  unfold integralZ Mirror.partition
  apply integral_congr_ae
  filter_upwards with U
  exact (congrArg (fun t : ℝ => Real.exp (-β*t)) (e U)).trans
    (Mirror.weight (l := l) U β).symm

def level (i : Axis) (p : Vertex x) : Fin (x i).val := ⟨(p i).val,ZMod.val_lt _⟩

def base (x : Shape) (i : Axis) (p : Vertex y) : Plane x i :=
  ⟨fun j => if j = i then 0 else (p j).val,by simp⟩

def extend (y : Shape) {i : Axis} (p : Plane x i) (k : Fin (y i).val) : Vertex y :=
  fun j => if j = i then k.val else (p.val j).val

theorem level_extend (y : Shape) (p : Plane x i) (k : Fin (y i).val) :
    level i (extend y p k) = k := by
  apply Fin.ext
  change (extend y p k i).val = k.val
  rw [extend,ite_eq_left rfl,ZMod.val_natCast_of_lt k.isLt]

theorem base_extend (h : SameBase i x y) (p : Plane x i) (k : Fin (y i).val) :
    base x i (extend y p k) = p := by
  apply Subtype.ext
  funext j
  by_cases b : j = i
  · subst j
    exact (show (base x i (extend y p k)).val i = 0 by simp [base]).trans p.property.symm
  have t : (p.val j).val < (y j).val := by rw [h j b]; exact ZMod.val_lt _
  simp only [base,extend,ite_eq_right b,ZMod.val_natCast_of_lt t,ZMod.natCast_zmod_val]

theorem extend_base (h : SameBase i x y) (p : Vertex y) :
    extend y (base x i p) (level i p) = p := by
  funext j
  by_cases b : j = i
  · subst j
    simp [extend,level]
  have t : (p j).val < (x j).val := by rw [← h j b]; exact ZMod.val_lt _
  simp only [base,extend,ite_eq_right b,level,ZMod.val_natCast_of_lt t,ZMod.natCast_zmod_val]

def coordinates (h : SameBase i x y) : Vertex y ≃ Fin (y i).val × Plane x i where
  toFun p := (level i p,base x i p)
  invFun z := extend y z.2 z.1
  left_inv := extend_base h
  right_inv z := Prod.ext (level_extend _ _ _) (base_extend h _ _)

/-- A step parallel to a plane, without any change of slice. -/
def move (p : Plane x i) {j : Axis} (a : j ≠ i) : Plane x i :=
  ⟨p.val + Pi.single j 1,by
    rw [Pi.add_apply,p.property,Pi.single_eq_of_ne a.symm,zero_add]⟩

theorem resize_add {m n : ℕ+} (h : m = n) (a b : ZMod m.val) :
    (((a+b).val : ℕ) : ZMod n.val) = (a.val : ZMod n.val) + (b.val : ZMod n.val) := by
  subst n
  simp

theorem extend_move (h : SameBase i x y) (p : Plane x i) {j : Axis} (a : j ≠ i)
    (k : Fin (y i).val) :
    extend y (move p a) k = extend y p k + Pi.single j 1 := by
  funext r
  by_cases b : r = i
  · subst r
    simp [extend,Pi.single_eq_of_ne a.symm]
  simp only [extend,move,ite_eq_right b,Pi.add_apply]
  rw [resize_add (h r b).symm]
  by_cases e : r = j
  · subst r
    rw [Pi.single_eq_same,Pi.single_eq_same]
    have u : ∀ m n : ℕ+, n = m →
        ((1 : ZMod m.val).val : ZMod n.val) = 1 := by
      intro m n t
      subst m
      simp
    exact congrArg (_ + ·) (u _ _ (h j a))
  simp [Pi.single_eq_of_ne e]

theorem extend_next (y : Shape) (p : Plane x i) (k : Fin (y i).val) :
    extend y p (WilsonChain.next k) = extend y p k + Pi.single i 1 := by
  funext j
  by_cases b : j = i
  · subst j
    simp only [extend,Pi.add_apply,Pi.single_eq_same,ite_true,WilsonChain.next]
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_one]
  simp [extend,b,Pi.single_eq_of_ne b]

/-- The spatial slice variables and the links going to the next
slice are integrated independently. Unused coordinates are harmless. -/
abbrev Input (g : GaugeGroup) (x : Shape) (n : ℕ) :=
  (Fin n → Field g x) × (Fin n → Field g x)

def put (y : Shape) (i : Axis) (w : Input g x (y i).val) : Field g y :=
  fun e => (if e.2 = i then w.2 else w.1) (level i e.1) ((base x i e.1).val,e.2)

theorem put_apply (h : SameBase i x y) (w : Input g x (y i).val)
    (p : Plane x i) (k : Fin (y i).val) (j : Axis) :
    put y i w (extend y p k,j) = (if j = i then w.2 else w.1) k (p.val,j) := by
  simp only [put,base_extend h,level_extend]

def joinHom (g : GaugeGroup) (x y : Shape) (i : Axis) : Input g x (y i).val →* Field g y where
  toFun := put y i
  map_one' := by funext e; unfold put; split <;> rfl
  map_mul' := by intro u v; funext e; simp only [Pi.mul_apply,put]; split <;> rfl

theorem put_cont (g : GaugeGroup) (x y : Shape) (i : Axis) :
    Continuous (put (g := g) (x := x) y i) := by
  refine continuous_pi fun e => ?_
  unfold put
  by_cases a : e.2 = i
  · simp only [ite_eq_left a]; fun_prop
  · simp only [ite_eq_right a]; fun_prop

theorem put_onto (g : GaugeGroup) (h : SameBase i x y) :
    Function.Surjective (put (g := g) (x := x) y i) := by
  intro U
  let f : Fin (y i).val → Field g x := fun k e =>
    U (extend y (base x i e.1) k,e.2)
  refine ⟨(f,f),?_⟩
  funext e
  have a (p : Plane x i) : base x i p.val = p := by
    apply Subtype.ext
    funext j
    by_cases b : j = i
    · subst j
      simp [base,p.property]
    simp [base,b]
  simp only [put,ite_self,f,a,extend_base h]

theorem law_haar (x : Shape) (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (n : ℕ) : (law (haar x ν) n).IsHaarMeasure := by
  have H : (haar x ν).IsHaarMeasure := Measure.pi.isHaarMeasure _
  exact Measure.pi.isHaarMeasure _

theorem put_law (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : SameBase i x y) :
    MeasurePreserving (put (x := x) y i)
      ((law (haar x ν) (y i).val).prod (law (haar x ν) (y i).val)) (haar y ν) := by
  have := law_haar x ν (y i).val
  have H : ((law (haar x ν) (y i).val).prod (law (haar x ν) (y i).val)).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  apply MonoidHom.measurePreserving (f := joinHom g x y i) (put_cont _ _ _ _) (put_onto _ h)
  rw [measure_univ,measure_univ]

def between (p : Plane x i) (j : Axis) (U V W : Field g x) :=
  1 - (colour g).trace (U (p.val,j) * (W (p.val + Pi.single j 1,i) *
    ((V (p.val,j))⁻¹ * (W (p.val,i))⁻¹)))

theorem between_reverse (p : Plane x i) (j : Axis) (U V W : Field g x) :
    between p j V U W⁻¹ = between p j U V W := by
  exact congrArg (fun x : ℝ => 1-x) (Mirror.trace_rotate (g := g) (W (p.val,i))
    (W (p.val + Pi.single j 1,i)) (U (p.val,j)) (V (p.val,j)))

abbrev CrossSection (x : Shape) (i : Axis) := Plane x i × Directions

def residual (i : Axis) (U : Field g x) :=
  ∑ z : CrossSection x i,
    if z.2.val.1 = i ∨ z.2.val.2 = i then 0
    else 1 - traceFace U z.1.val z.2.val.1 z.2.val.2

def crossing (i : Axis) (U V W : Field g x) :=
  ∑ z : CrossSection x i,
    if z.2.val.1 = i then between z.1 z.2.val.2 U V W
    else if z.2.val.2 = i then between z.1 z.2.val.1 U V W else 0

def price (i : Axis) (U V W : Field g x) :=
  crossing i U V W + (residual i U + residual i V)/2

theorem price_reverse (i : Axis) (U V W : Field g x) :
    price i V U W⁻¹ = price i U V W := by
  unfold price crossing
  simp only [between_reverse,add_comm (residual i V) (residual i U)]

theorem price_cont {A : Type} [TopologicalSpace A] {U V W : A → Field g x}
    (i : Axis) (u : Continuous U) (v : Continuous V) (w : Continuous W) :
    Continuous (fun t => price i (U t) (V t) (W t)) := by
  have a (F : A → Field g x) (e : Continuous F) :
      Continuous (fun t => residual i (F t)) := by
    unfold residual
    apply continuous_finsetSum
    intro z _
    by_cases r : z.2.val.1 = i ∨ z.2.val.2 = i
    · simp only [ite_eq_left r]; exact continuous_const
    simp only [ite_eq_right r,traceFace]
    exact continuous_const.sub ((colour g).cont_trace.comp (by fun_prop))
  have b (p : Plane x i) (j : Axis) :
      Continuous (fun t => between p j (U t) (V t) (W t)) := by
    unfold between
    exact continuous_const.sub ((colour g).cont_trace.comp (by fun_prop))
  apply Continuous.add _ (((a U u).add (a V v)).div_const 2)
  unfold crossing
  apply continuous_finsetSum
  intro z _
  by_cases r : z.2.val.1 = i
  · simp only [ite_eq_left r]; exact b _ _
  by_cases s : z.2.val.2 = i
  · simp only [ite_eq_right r,ite_eq_left s]; exact b _ _
  simp only [ite_eq_right r,ite_eq_right s]
  exact continuous_const

def boltzmann (β : ℝ) (i : Axis) (U V W : Field g x) : ℂ :=
  (Real.exp (-β * price i U V W) : ℂ)

theorem boltzmann_cont {A : Type} [TopologicalSpace A] {U V W : A → Field g x}
    (β : ℝ) (i : Axis) (u : Continuous U) (v : Continuous V) (w : Continuous W) :
    Continuous (fun t => boltzmann β i (U t) (V t) (W t)) :=
  Complex.continuous_ofReal.comp (continuous_const.mul (price_cont i u v w)).rexp

set_option maxHeartbeats 550000 in
def sheet (x : Shape) (i : Axis) (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ) :
    Sheet (Field g x) :=
  ⟨fun p => ∫ W, boltzmann β i p.1 p.2 W ∂haar x ν,
    by
      apply WilsonGluing.avg (haar x ν) (Y := Field g x × Field g x)
        (f := fun p W => boltzmann β i p.1 p.2 W)
      exact boltzmann_cont (A := (Field g x × Field g x) × Field g x)
        (U := fun t => t.1.1) (V := fun t => t.1.2) (W := fun t => t.2)
        β i (by fun_prop) (by fun_prop) (by fun_prop)⟩

theorem sheet_apply (x : Shape) (i : Axis) (ν : Measure g.image) [IsProbabilityMeasure ν]
    (β : ℝ) (U V : Field g x) :
    sheet x i ν β (U,V) = ∫ W, boltzmann β i U V W ∂haar x ν := rfl

theorem sheet_adj (x : Shape) (i : Axis) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ) :
    adj (sheet x i ν β) = sheet x i ν β := by
  apply ContinuousMap.ext
  rintro ⟨U,V⟩
  rw [adj_apply,sheet_apply,sheet_apply,← integral_conj]
  have := WilsonResampling.inv_haar (haar x ν)
  have m := Measure.measurePreserving_inv (haar x ν)
  have c : Continuous (fun W => conj (boltzmann β i V U W)) :=
    (boltzmann_cont (U := fun _ : Field g x => V) (V := fun _ => U) (W := id)
      β i continuous_const continuous_const continuous_id).star
  have e := integral_map (μ := haar x ν) m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at e
  rw [e]
  simp only [boltzmann,price_reverse,Complex.conj_ofReal]

theorem parallel_face (h : SameBase i x y) (w : Input g x (y i).val)
    (p : Plane x i) (k : Fin (y i).val) {j a : Axis} (u : j ≠ i) (v : a ≠ i) :
    traceFace (put y i w) (extend y p k) j a = traceFace (w.1 k) p.val j a := by
  unfold traceFace
  rw [← extend_move h p u k,← extend_move h p v k]
  simp only [put_apply h,ite_eq_right u,ite_eq_right v,move]

theorem transverse_face (h : SameBase i x y) (w : Input g x (y i).val)
    (p : Plane x i) (k : Fin (y i).val) {j : Axis} (u : j ≠ i) :
    1 - traceFace (put y i w) (extend y p k) j i =
      between p j (w.1 k) (w.1 (WilsonChain.next k)) (w.2 k) := by
  unfold traceFace
  rw [← extend_move h p u k,← extend_next]
  simp only [put_apply h,ite_eq_right u,ite_true,move,between]

theorem faces (h : SameBase i x y) (w : Input g x (y i).val) (k : Fin (y i).val) :
    (∑ z : CrossSection x i, (1 - traceFace (put y i w)
      (extend y z.1 k) z.2.val.1 z.2.val.2)) =
      crossing i (w.1 k) (w.1 (WilsonChain.next k)) (w.2 k) + residual i (w.1 k) := by
  unfold crossing residual
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨p,⟨⟨j,a⟩,d⟩⟩ _
  change j < a at d
  by_cases u : j = i
  · subst j
    simp only [ite_true,true_or,add_zero]
    rw [swap_face]
    exact transverse_face h w p k (ne_of_gt d)
  by_cases v : a = i
  · subst a
    simp only [ite_eq_right u,ite_true,or_true,add_zero]
    exact transverse_face h w p k u
  simp only [ite_eq_right u,ite_eq_right v,ite_eq_right (not_or_intro u v),zero_add,parallel_face h w p k u v]

theorem planes (h : SameBase i x y) (f : Vertex y × Directions → ℝ) :
    ∑ z, f z = ∑ k : Fin (y i).val, ∑ z : CrossSection x i, f (extend y z.1 k,z.2) := by
  rw [Fintype.sum_prod_type,← (coordinates h).symm.sum_comp
    (fun p => ∑ d : Directions, f (p,d)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  rfl

theorem rotate {n : ℕ} (k : Fin n) : WilsonChain.next k = finRotate n k := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    induction k using Fin.lastCases with
    | last => rw [WilsonChain.next_last,finRotate_last]
    | cast k =>
      rw [WilsonChain.next_cast]
      exact (finRotate_of_lt k.isLt).symm

theorem sum_price (h : SameBase i x y) (w : Input g x (y i).val) :
    energy (put y i w) = ∑ k : Fin (y i).val,
      price i (w.1 k) (w.1 (WilsonChain.next k)) (w.2 k) := by
  rw [energy,planes h]
  simp only [faces h w,price,Finset.sum_add_distrib,← Finset.sum_div]
  have r := Equiv.sum_comp (finRotate (y i).val) (fun k => residual i (w.1 k))
  simp only [rotate]
  linarith only [r]

theorem product_formula {n : ℕ} (x : Shape) (i : Axis)
    (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ)
    (u v : Fin n → Field g x) :
    (∏ k : Fin n, sheet x i ν β (u k,v k)) =
      ∫ w, (Real.exp (-β * ∑ k, price i (u k) (v k) (w k)) : ℂ) ∂law (haar x ν) n := by
  have e := integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n => haar x ν)
    (fun k W => boltzmann β i (u k) (v k) W)
  simpa only [sheet_apply,boltzmann,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod,law] using e.symm

theorem integral_assembly (h : SameBase i x y)
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (f : Field g y → ℂ) (c : Continuous f) :
    (∫ U, f U ∂haar y ν) = ∫ z, ∫ w, f (put y i (z,w))
      ∂law (haar x ν) (y i).val ∂law (haar x ν) (y i).val := by
  let μ := law (haar x ν) (y i).val
  have m := put_law ν h
  have e := integral_map (μ := μ.prod μ) m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at e
  exact e.trans (integral_prod _ (WilsonGluing.compact_int (c.comp (put_cont g x y i))))

theorem periodic (h : SameBase i x y)
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ) :
    (integralZ ν β y : ℂ) = ∫ z, cyclic (sheet x i ν β) z ∂law (haar x ν) (y i).val := by
  let f : Field g y → ℂ := fun U => (Real.exp (-β * energy U) : ℂ)
  have c : Continuous f := Complex.continuous_ofReal.comp
    (continuous_const.mul (energy_cont g y)).rexp
  unfold integralZ
  refine (integral_ofReal (𝕜 := ℂ) (μ := haar y ν)
    (f := fun U => Real.exp (-β * energy U))).symm.trans ?_
  refine (integral_assembly h ν f c).trans ?_
  apply integral_congr_ae
  filter_upwards with z
  rw [cyclic,product_formula x i ν β z (fun k => z (WilsonChain.next k))]
  simp only [f,sum_price h]

/-- The side length in each direction is twice the argument. -/
def Z (ν : Measure g.image) (β : ℝ) (x : Shape) := integralZ ν β (both x)

theorem doubled (h : SameBase i x y) : SameBase i (both x) (both y) := by
  intro j e
  simp only [both,h j e]

theorem by_moment (h : SameBase i x y)
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ) :
    Z ν β y = moment (haar (both x) ν) (sheet (both x) i ν β) (y i).val := by
  apply Complex.ofReal_injective
  rw [Z,periodic (doubled h)]
  rw [show (both y i).val = 2*(y i).val by simp [both,PNat.mul_coe]]
  exact even_formula _ (sheet_adj _ _ _ _) (y i).pos

theorem transfer (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ) :
    Transfer (Z ν β) := by
  have p : ∀ x, 0 < Z ν β x := fun x => positive ν β (both x)
  have h (i : Axis) (x : Shape) :=
    directional (haar (both x) ν) (sheet_adj (both x) i ν β) p x i
      (fun _ h => by_moment h ν β)
  exact ⟨p,of_coordinate (fun i x => (h i x).1),fun i x => (h i x).2⟩

end Rectangle

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Rectangle.square
#print axioms WilsonPublicCheck.Rectangle.put_law
#print axioms WilsonPublicCheck.Rectangle.sheet_adj
#print axioms WilsonPublicCheck.Rectangle.sum_price
#print axioms WilsonPublicCheck.Rectangle.periodic
#print axioms WilsonPublicCheck.Rectangle.by_moment
#print axioms WilsonPublicCheck.Rectangle.transfer
