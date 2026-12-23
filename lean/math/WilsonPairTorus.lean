import math.WilsonPair
import math.WilsonAreaLaw
import math.WilsonInfinite

/-!
# A square and its copy one time step later

Take a spatial square at time zero and the same square at time one. Multiply the
character of the first by the inverse Wilson weight of the plaquettes which touch it
from below, and the character of the second by the inverse weight from above. What
remains between them is the weight of four plaquettes. The eight links can then be
integrated exactly, and the time links drop out by gauge invariance.

On every torus of side at least five, and at every real β, the mean of the product is
therefore an explicit integral over eight group elements times a constant which does
not depend on the two functions of the squares.
-/

set_option autoImplicit false

namespace Theory.WilsonPair
open Filter Topology MeasureTheory Real Theory.WilsonTransfer Theory.WilsonLocal
  Theory.WilsonInfinite Theory.WilsonResampling
noncomputable section

/-! ## Links and plaquettes on ℤ^d -/

/-- Directions of the four links of the square, in plaquette order. -/
def way : Fin 4 → Axis := ![1,2,1,2]

/-- Starting points of the four links. -/
def foot : Fin 4 → Axis → ℤ := ![0,unit 1,unit 2,0]

def bottom (i : Fin 4) : Cell := (foot i,way i)
def top (i : Fin 4) : Cell := (foot i + unit 0,way i)

/-- Time links at the two ends of a link of the square. -/
def rise (i : Fin 4) : Cell := (foot i,0)
def fall (i : Fin 4) : Cell := (foot i + unit (way i),0)

theorem way_pos (i : Fin 4) : (0 : Axis) < way i := by revert i; decide

/-- The plaquette spanned by a link of the square and the time direction. -/
def rung (i : Fin 4) : (Axis → ℤ) × Plane := (foot i,⟨(0,way i),way_pos i⟩)

def rungs : Finset ((Axis → ℤ) × Plane) := Finset.univ.image rung

/-- The other plaquettes touching the first square. -/
def below : Finset ((Axis → ℤ) × Plane) :=
  (Finset.univ.biUnion fun i => around unit (bottom i)) \ rungs

/-- The other plaquettes touching the second square. -/
def above : Finset ((Axis → ℤ) × Plane) :=
  (Finset.univ.biUnion fun i => around unit (top i)) \ rungs

theorem below_past : ∀ p ∈ below, ∀ e ∈ (grid unit).links p,
    if e.2 = 0 then e.1 0 ≤ -1 else e.1 0 ≤ 0 := by decide +kernel

theorem above_future : ∀ p ∈ above, ∀ e ∈ (grid unit).links p, 1 ≤ e.1 0 := by decide +kernel

theorem apart : Disjoint below above := by decide +kernel

theorem rung_inj : Function.Injective rung := by decide +kernel

theorem near : ∀ p ∈ below ∪ above ∪ rungs, ∀ a, (p.1 a).natAbs ≤ 2 := by decide +kernel

/-- The eight links of the two squares. -/
def ends : Fin 4 ⊕ Fin 4 → Cell := Sum.elim bottom top

theorem ends_inj : Function.Injective ends := by decide +kernel

theorem ends_near : ∀ i, ∀ a, ((ends i).1 a).natAbs ≤ 2 := by decide +kernel

theorem ends_space : ∀ i, (ends i).2 ≠ 0 := by decide +kernel

/-! ## The same plaquettes on a torus -/

section
variable (L : ℕ)

def wrapFace [Extra] (p : (Axis → ℤ) × Plane) : Site L × Plane := (wrapSite L p.1,p.2)

theorem wrap_around [Extra] (e : Cell) :
    around (side L) (wrap L e) = (around unit e).image (wrapFace L) := by
  unfold around
  rw [Finset.image_union,Finset.image_image,Finset.image_image]
  congr 1
  refine Finset.image_congr fun p _ => Prod.ext ?_ rfl
  exact (wrap_sub L e.1 _).symm

variable {L}

theorem site_inj (h : 5 ≤ L) {v w : Axis → ℤ} (hv : ∀ a, (v a).natAbs ≤ 2)
    (hw : ∀ a, (w a).natAbs ≤ 2) (e : wrapSite L v = wrapSite L w) : v = w := by
  funext a
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub (v a) (w a) L).mp (congrFun e a)
  have x := hv a
  have y := hw a
  have z := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
  omega

theorem face_inj (h : 5 ≤ L) :
    Set.InjOn (wrapFace L) (below ∪ above ∪ rungs : Finset ((Axis → ℤ) × Plane)) := by
  intro p hp q hq e
  exact Prod.ext (site_inj h (near p (Finset.mem_coe.mp hp)) (near q (Finset.mem_coe.mp hq))
    (congrArg (fun r : Site L × Plane => r.1) e)) (congrArg (fun r : Site L × Plane => r.2) e)

theorem wrap_ends_inj (h : 5 ≤ L) : Function.Injective fun i => wrap L (ends i) := by
  intro i j e
  exact ends_inj (Prod.ext (site_inj h (ends_near i) (ends_near j)
    (congrArg (fun r : Link L => r.1) e)) (congrArg (fun r : Link L => r.2) e))

variable (L) [NeZero L]

/-- The plaquettes of the torus which do not touch the two squares. -/
def rest : Finset (Site L × Plane) :=
  Finset.univ \ (below ∪ above ∪ rungs).image (wrapFace L)

theorem rest_apart {p : Site L × Plane} (hp : p ∈ rest L) (i : Fin 4 ⊕ Fin 4) :
    wrap L (ends i) ∉ (grid (side L)).links p := by
  intro h
  have a := (mem_around (side L) (wrap L (ends i)) p).mpr h
  rw [wrap_around] at a
  obtain ⟨q,hq,e⟩ := Finset.mem_image.mp a
  refine (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨q,?_,e⟩)
  by_cases r : q ∈ rungs
  · exact Finset.mem_union_right _ r
  refine Finset.mem_union_left _ ?_
  rcases i with i|i
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩,r⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩,r⟩)

end

/-! ## The two observables -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (β : ℝ)

/-- The cost of a plaquette of ℤ^d. -/
def cost [Extra] (p : (Axis → ℤ) × Plane) (x : Cell → G) : ℝ := β * (1 - R.trace ((grid unit).face p x))

theorem cost_cont [Extra] (p : (Axis → ℤ) × Plane) : Continuous (cost R β p) := by
  have c : Continuous ((grid unit).face (G := G) p) := by unfold Sides.face; fun_prop
  exact continuous_const.mul (continuous_const.sub (R.cont_trace.comp c))

/-- A function of the first square with the weight from below removed. -/
def lower (f : C(G,ℝ)) : C(Cell → G,ℝ) :=
  ⟨fun x => exp (∑ p ∈ below, cost R β p x) * f (square fun i => x (bottom i)),by
    have a (p) := cost_cont R β p
    have s := square_cont (G := G)
    fun_prop⟩

/-- A function of the second square with the weight from above removed. -/
def upper (f : C(G,ℝ)) : C(Cell → G,ℝ) :=
  ⟨fun x => exp (∑ p ∈ above, cost R β p x) * f (square fun i => x (top i)),by
    have a (p) := cost_cont R β p
    have s := square_cont (G := G)
    fun_prop⟩

/-- The second square seen from the first one, along the four time links. -/
def dress (x : Cell → G) (i : Fin 4) : G := x (rise i) * x (top i) * (x (fall i))⁻¹

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem dress_square (x : Cell → G) : square (dress x) =
    x (rise 0) * square (fun i => x (top i)) * (x (rise 0))⁻¹ := by
  have a : fall 0 = rise 1 := by decide +kernel
  have b : fall 1 = fall 2 := by decide +kernel
  have c : rise 2 = fall 3 := by decide +kernel
  have d : rise 3 = rise 0 := by decide +kernel
  simp only [square,dress,a,b,c,d]
  group

omit [IsTopologicalGroup G] in
theorem rung_cost (x : Cell → G) (i : Fin 4) :
    cost R β (rung i) x = β * (1 - R.trace (x (bottom i) * (dress x i)⁻¹)) := by
  have e : (grid unit).face (rung i) x = dress x i * (x (bottom i))⁻¹ := by
    simp only [Sides.face,grid,rung,dress,rise,top,fall,bottom,mul_assoc]
  rw [cost,e,← R.inverse,mul_inv_rev,inv_inv]

omit [IsTopologicalGroup G] in
theorem kernel_rungs (x : Cell → G) : R.kernel β (fun i => x (bottom i)) (dress x) =
    exp (-(∑ p ∈ rungs, cost R β p x)) := by
  rw [rungs,Finset.sum_image fun _ _ _ _ h => rung_inj h]
  simp only [rung_cost]
  rw [Colour.kernel,Colour.interaction,← Finset.mul_sum,Finset.sum_sub_distrib,neg_mul]
  simp

/-! ## Exact integration on a torus -/

variable (L : ℕ) [NeZero L]

/-- Weight of the plaquettes away from the two squares. -/
def outer : C(Link L → G,ℝ) :=
  ⟨fun x => exp (-(∑ p ∈ rest L, WilsonAreaLaw.price R β p x)),by fun_prop⟩

variable {L}

theorem weight_split (h : 5 ≤ L) (f g : C(G,ℝ)) (hg : ∀ u a, g (u * a * u⁻¹) = g a)
    (x : Link L → G) :
    WilsonAreaLaw.gibbs R L β x * (lower R β f (unroll L x) * upper R β g (unroll L x)) =
      (f (square fun i => unroll L x (bottom i)) * g (square (dress (unroll L x))) *
        R.kernel β (fun i => unroll L x (bottom i)) (dress (unroll L x))) * outer R β L x := by
  have c (p : (Axis → ℤ) × Plane) :
      WilsonAreaLaw.price R β (wrapFace L p) x = cost R β p (unroll L x) := by
    change β * (1 - R.trace _) = _
    rw [wrapFace,face_unroll]
    rfl
  have d : Disjoint (below ∪ above) rungs :=
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint,Finset.sdiff_disjoint⟩
  have s : ∑ p, WilsonAreaLaw.price R β p x =
      (∑ p ∈ rest L, WilsonAreaLaw.price R β p x) + ((∑ p ∈ below, cost R β p (unroll L x)) +
        (∑ p ∈ above, cost R β p (unroll L x)) + ∑ p ∈ rungs, cost R β p (unroll L x)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ((below ∪ above ∪ rungs).image (wrapFace L))),
      Finset.sum_image (face_inj h),Finset.sum_union d,Finset.sum_union apart]
    simp only [c]
    rfl
  rw [kernel_rungs,dress_square,hg]
  change exp (-(∑ p, WilsonAreaLaw.price R β p x)) *
    ((exp _ * f _) * (exp _ * g _)) = _ * exp (-(∑ p ∈ rest L, WilsonAreaLaw.price R β p x))
  rw [s,neg_add,neg_add,neg_add,exp_add,exp_add,exp_add,exp_neg (∑ p ∈ below, _),
    exp_neg (∑ p ∈ above, _)]
  have a := (exp_pos (∑ p ∈ below, cost R β p (unroll L x))).ne'
  have b := (exp_pos (∑ p ∈ above, cost R β p (unroll L x))).ne'
  field_simp

variable [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Nonempty N] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- The links of the two squares on the torus. -/
def held (L : ℕ) : Set (Link L) := Set.range fun i => wrap L (ends i)

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Nonempty N] in
theorem outer_uses : Uses (held L)ᶜ (outer R β L) := by
  intro x y h
  refine congrArg (fun t => exp (-t)) (Finset.sum_congr rfl fun p hp => ?_)
  have k (e : Link L) (he : e ∈ (grid (side L)).links p) : x e = y e := by
    refine h ?_
    rintro ⟨i,rfl⟩
    exact rest_apart L hp i he
  change β * (1 - R.trace (_ * _)) = β * (1 - R.trace (_ * _))
  rw [k _ (by simp [Sides.links]),k _ (by simp [Sides.links]),k _ (by simp [Sides.links]),
    k _ (by simp [Sides.links])]

/-- Reading the eight links of a configuration. -/
def read (L : ℕ) : (Link L → G) →* Edges G × Edges G where
  toFun z := (fun i => z (wrap L (bottom i)),fun i => z (wrap L (top i)))
  map_one' := rfl
  map_mul' _ _ := rfl

omit [T2Space G] [Nonempty N] in
theorem read_law (h : 5 ≤ L) : MeasurePreserving (read (G := G) L)
    (Measure.pi fun _ : Link L => ν) ((haar4 ν).prod (haar4 ν)) := by
  have : ((haar4 ν).prod (haar4 ν)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have c : Continuous (read (G := G) L) := by
    change Continuous fun z : Link L → G =>
      ((fun i => z (wrap L (bottom i)),fun i => z (wrap L (top i))) : Edges G × Edges G)
    fun_prop
  have s : Function.Surjective (read (G := G) L) := by
    rintro ⟨a,b⟩
    refine ⟨Function.extend (fun i => wrap L (ends i)) (Sum.elim a b) 1,Prod.ext ?_ ?_⟩
    · funext i
      exact (wrap_ends_inj h).extend_apply (Sum.elim a b) 1 (Sum.inl i)
    · funext i
      exact (wrap_ends_inj h).extend_apply (Sum.elim a b) 1 (Sum.inr i)
  apply MonoidHom.measurePreserving (f := read (G := G) L) c s
  rw [measure_univ,measure_univ]

omit [T2Space G] in
/-- The eight links integrate to a constant, whatever the time links are. -/
theorem eight_links (h : 5 ≤ L) {H : Edges G × Edges G → ℝ} (hH : Continuous H)
    (x : Link L → G) :
    ∫ z, H ((fun i => unroll L (mask (held L) z * x) (bottom i)),
      dress (unroll L (mask (held L) z * x))) ∂(Measure.pi fun _ : Link L => ν) =
      ∫ p, H p ∂(haar4 ν).prod (haar4 ν) := by
  classical
  let μ2 := (haar4 ν).prod (haar4 ν)
  have : μ2.IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have r : μ2.IsMulRightInvariant := haar_right μ2
  let a : Edges G × Edges G := (1,fun i => unroll L x (rise i))
  let b : Edges G × Edges G := (fun i => unroll L x (bottom i),
    fun i => unroll L x (top i) * (unroll L x (fall i))⁻¹)
  have i1 (z : Link L → G) (i : Fin 4 ⊕ Fin 4) :
      unroll L (mask (held L) z * x) (ends i) = z (wrap L (ends i)) * x (wrap L (ends i)) := by
    change mask (held L) z (wrap L (ends i)) * x (wrap L (ends i)) = _
    rw [mask,if_pos ⟨i,rfl⟩]
  have i2 (z : Link L → G) (v : Axis → ℤ) :
      unroll L (mask (held L) z * x) (v,0) = unroll L x (v,0) := by
    change mask (held L) z (wrap L (v,0)) * x (wrap L (v,0)) = x (wrap L (v,0))
    rw [mask,if_neg,one_mul]
    rintro ⟨i,e⟩
    exact ends_space i (congrArg (fun r : Link L => r.2) e)
  have e (z : Link L → G) : ((fun i => unroll L (mask (held L) z * x) (bottom i)),
      dress (unroll L (mask (held L) z * x))) = a * read L z * b := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact (i1 z (Sum.inl i)).trans (by simp [a,b,read,unroll,ends])
    · have t := i1 z (Sum.inr i)
      change unroll L (mask (held L) z * x) (top i) = _ at t
      simp only [dress]
      rw [t,rise,fall,i2,i2]
      simp [a,b,read,unroll,ends,rise,fall,mul_assoc]
  simp only [e]
  have m := read_law (G := G) ν h
  have k := integral_map (μ := Measure.pi fun _ : Link L => ν) m.measurable.aemeasurable
    (f := fun p => H (a * p * b)) (by fun_prop : Continuous _).aestronglyMeasurable
  rw [m.map_eq] at k
  have s := integral_mul_right_eq_self (μ := μ2) (fun p => H (a * p)) b
  simp only [← mul_assoc] at s
  exact k.symm.trans (s.trans (integral_mul_left_eq_self (μ := μ2) H a))

omit [Nonempty N] in
/-- **Exact mean of the two observables on a torus.** -/
theorem torus_tube (h : 5 ≤ L) (f g : C(G,ℝ)) (hg : ∀ u a, g (u * a * u⁻¹) = g a) :
    ∫ x, lower R β f (unroll L x) * upper R β g (unroll L x) ∂law R ν L β =
      tube R ν β f g * ((∫ x, outer R β L x ∂(Measure.pi fun _ : Link L => ν)) /
        ∫ x, WilsonAreaLaw.gibbs R L β x ∂(Measure.pi fun _ : Link L => ν)) := by
  let μ := Measure.pi fun _ : Link L => ν
  have hr : μ.IsMulRightInvariant := haar_right μ
  have kc := R.kernel_cont (E := Fin 4) β
  have sc := square_cont (G := G)
  let H (p : Edges G × Edges G) := f (square p.1) * g (square p.2) * R.kernel β p.1 p.2
  have hH : Continuous H := by unfold H; fun_prop
  have dc : Continuous fun x : Link L → G =>
      ((fun i => unroll L x (bottom i),dress (unroll L x)) : Edges G × Edges G) := by
    have u := unroll_cont (G := G) L
    unfold dress
    fun_prop
  let K : C(Link L → G,ℝ) := ⟨fun x => H (fun i => unroll L x (bottom i),dress (unroll L x)),
    hH.comp dc⟩
  have p : prior μ (held L) K = ContinuousMap.const _ (tube R ν β f g) := by
    ext x
    rw [prior_apply]
    exact eight_links ν h hH x
  have e : ∫ x, (K * outer R β L) x ∂μ = tube R ν β f g * ∫ x, outer R β L x ∂μ := by
    rw [← prior_integral μ (held L),prior_product μ (held L) (outer_uses R β),p]
    simp only [ContinuousMap.mul_apply,ContinuousMap.const_apply]
    exact integral_const_mul _ _
  have w := WilsonAreaLaw.law_mean (L := L) R ν β
    ((lower R β f * upper R β g).comp (unrollMap L))
  refine w.trans ?_
  change (∫ x, WilsonAreaLaw.gibbs R L β x *
    (lower R β f (unroll L x) * upper R β g (unroll L x)) ∂μ) / _ = _
  simp only [weight_split R β h f g hg]
  rw [← mul_div_assoc,← e]
  rfl

end
end
end Theory.WilsonPair
