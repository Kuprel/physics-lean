import math.WilsonSector

/-!
# Moving finitely many links

Take an infinite-volume limit of the Wilson laws and multiply the links of a finite set S on
the right by fixed group elements. The state changes only by the change of the weight of the
plaquettes around S (`Limit.move`). This holds for every limit and at every real β. It is the
integrated form of the conditional equations of the Wilson weight for the links of S.

`renew` averages an observable over the links of S with the local weight. When S lies at
times later than zero, this does not change the state of an observable of the half space
(`Realizes.renewed`).
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonPair (cost cost_cont wrapFace wrap_around)
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Moves on a torus -/

section
variable {I J G : Type} [Fintype I] [Fintype J] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulRightInvariant]

/-- Right multiplication changes a weighted invariant measure by the change of the weight. -/
theorem tilt_move (e : J → C(I → G,ℝ)) (a : I → G) (f : C(I → G,ℝ)) :
    ∫ x, f (x * a) * Real.exp (∑ j, e j x - ∑ j, e j (x * a))
        ∂WilsonResampling.tilt μ (WilsonResampling.density e) =
      ∫ x, f x ∂WilsonResampling.tilt μ (WilsonResampling.density e) := by
  let d := WilsonResampling.density e
  have hd : ∀ x, 0 < d x := WilsonResampling.density_pos e
  let g : C(I → G,ℝ) :=
    ⟨fun x => f (x * a) * Real.exp (∑ j, e j x - ∑ j, e j (x * a)),by fun_prop⟩
  have p : ∫ x, g x ∂WilsonResampling.tilt μ d = WilsonResampling.mean μ d g :=
    WilsonResampling.integral_tilt μ d hd g
  have q : ∫ x, f x ∂WilsonResampling.tilt μ d = WilsonResampling.mean μ d f :=
    WilsonResampling.integral_tilt μ d hd f
  refine p.trans (Eq.trans ?_ q.symm)
  change (∫ x, d x * g x ∂μ) / _ = (∫ x, d x * f x ∂μ) / _
  congr 1
  rw [← integral_mul_right_eq_self (fun x => d x * f x) a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change Real.exp (-∑ j, e j x) * (f (x * a) * Real.exp (∑ j, e j x - ∑ j, e j (x * a))) =
    Real.exp (-∑ j, e j (x * a)) * f (x * a)
  rw [mul_left_comm,← Real.exp_add,mul_comm]
  congr 2
  ring

end

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (β : ℝ)

/-- The action of finitely many plaquettes of ℤ^d. -/
def load (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) : ℝ := ∑ p ∈ B, cost R β p x

theorem load_cont (B : Finset ((Axis → ℤ) × Plane)) : Continuous (load R β B) :=
  continuous_finsetSum _ fun p _ => cost_cont R β p

omit [IsTopologicalGroup G] in
theorem load_local {B : Finset ((Axis → ℤ) × Plane)} {x y : Cell → G}
    (h : ∀ p ∈ B, ∀ e ∈ (grid unit).links p, x e = y e) : load R β B x = load R β B y :=
  Finset.sum_congr rfl fun p hp => cost_local R (h p hp)

omit [IsTopologicalGroup G] in
theorem load_regauge (B : Finset ((Axis → ℤ) × Plane)) (h : (Axis → ℤ) → G) (x : Cell → G) :
    load R β B (regauge h x) = load R β B x :=
  Finset.sum_congr rfl fun p _ => cost_regauge R β p h x

/-- The link of ℤ^d closest to the origin which wraps to a given link of a torus. -/
def closest {L : ℕ} (l : Link L) : Cell := (fun a => (l.1 a).valMinAbs,l.2)

theorem wrap_closest {L : ℕ} (l : Link L) : wrap L (closest l) = l :=
  Prod.ext (funext fun _ => ZMod.coe_valMinAbs _) rfl

theorem closest_wrap (k : ℕ) {e : Cell} (he : size e ≤ k) : closest (wrap (2*k+1+1) e) = e := by
  refine Prod.ext (funext fun a => ?_) rfl
  have := (coord_le e a).trans he
  change ((e.1 a : ℤ) : ZMod (2*k+1+1)).valMinAbs = e.1 a
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,?_,?_⟩ <;> push_cast <;> omega

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Multiplication of the links in S, on a large torus and on ℤ^d. -/
theorem unroll_move (k : ℕ) (S : Finset Cell) (u : S → G) (x : Link (2*k+1+1) → G) {e : Cell}
    (he : size e ≤ k) : unroll (2*k+1+1) (x * fun l => fill S u (closest l)) e =
      (unroll (2*k+1+1) x * fill S u) e :=
  congrArg (fun i => x (wrap _ e) * fill S u i) (closest_wrap k he)

/-- The change of the full action on a large torus is the change of the action of the
plaquettes around S. -/
theorem torus_load (k : ℕ) {S : Finset Cell} {B : Finset ((Axis → ℤ) × Plane)}
    (hB : ∀ e ∈ S, around unit e ⊆ B) (near : ∀ p ∈ B, ∀ e ∈ (grid unit).links p, size e ≤ k)
    (u : S → G) (x : Link (2*k+1+1) → G) :
    ∑ p, WilsonMirror.energy R β p x -
        ∑ p, WilsonMirror.energy R β p (x * fun l => fill S u (closest l)) =
      load R β B (unroll _ x) - load R β B (unroll _ x * fill S u) := by
  classical
  let L := 2*k+1+1
  let a : Link L → G := fun l => fill S u (closest l)
  have here (y : Link L → G) (p : (Axis → ℤ) × Plane) :
      WilsonMirror.energy R β (wrapFace L p) y = cost R β p (unroll L y) :=
    congrArg (fun g : G => β * (1 - R.trace g)) (face_unroll L p.1 p.2 y)
  -- plaquettes which do not come from B keep their action
  have away : ∀ p ∉ B.image (wrapFace L),
      WilsonMirror.energy R β p x - WilsonMirror.energy R β p (x * a) = 0 := by
    intro p hp
    have f : (grid (side L)).face p (x * a) = (grid (side L)).face p x := by
      refine face_local _ p fun l hl => ?_
      have z : closest l ∉ S := fun m => by
        have q := (mem_around (side L) l p).mpr hl
        rw [← wrap_closest l,wrap_around] at q
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp q
        exact hp (Finset.mem_image_of_mem _ (hB _ m hj))
      change x l * fill S u (closest l) = x l
      rw [fill,dite_eq_right z,mul_one]
    exact sub_eq_zero.mpr (congrArg (fun g : G => β * (1 - R.trace g)) f.symm)
  have inj : Set.InjOn (wrapFace L) (B : Set ((Axis → ℤ) × Plane)) := by
    intro p hp q hq e
    have s (r : (Axis → ℤ) × Plane) (hr : r ∈ B) : size (r.1,r.2.val.1) ≤ k :=
      near r hr _ (by simp [Sides.links,grid])
    have c : wrap L (p.1,p.2.val.1) = wrap L (q.1,q.2.val.1) :=
      Prod.ext (congrArg (fun t : Site L × Plane => t.1) e)
        (congrArg (fun t : Site L × Plane => t.2.val.1) e)
    have d := congrArg closest c
    rw [closest_wrap k (s p hp),closest_wrap k (s q hq)] at d
    exact Prod.ext (congrArg (fun t : Cell => t.1) d)
      (congrArg (fun t : Site L × Plane => t.2) e)
  change ∑ p, WilsonMirror.energy R β p x - ∑ p, WilsonMirror.energy R β p (x * a) = _
  rw [← Finset.sum_sub_distrib,← Finset.sum_subset (Finset.subset_univ (B.image (wrapFace L)))
    (fun p _ hp => away p hp),Finset.sum_image inj,load,load,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [here,here]
  exact congrArg (cost R β p (unroll L x) - ·)
    (cost_local R fun e he => unroll_move k S u x (near p hp e he))

end

/-! ## Moves in infinite volume -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {S : Finset Cell}
  {B : Finset ((Axis → ℤ) × Plane)}

/-- **Multiplying finitely many links changes a limit state by the local weight only.** Here B
contains the plaquettes around the links of S. -/
theorem Limit.move (h : Limit R ν β P) (hB : ∀ e ∈ S, around unit e ⊆ B) (u : S → G)
    {s : Finset Cell} {f : C(Cell → G,ℝ)} (hf : Uses s f) :
    ∫ x, f (x * fill S u) * Real.exp (load R β B x - load R β B (x * fill S u)) ∂P =
      ∫ x, f x ∂P := by
  classical
  obtain ⟨l,nb,hl,t⟩ := h.tends
  have c := load_cont R β B
  let g : C(Cell → G,ℝ) :=
    ⟨fun x => f (x * fill S u) * Real.exp (load R β B x - load R β B (x * fill S u)),by fun_prop⟩
  let t' := s ∪ B.biUnion (grid WilsonInfinite.unit).links
  refine tendsto_nhds_unique_of_eventuallyEq (t g) (t f) ?_
  filter_upwards [(eventually_ge_atTop (t'.sup size)).filter_mono hl] with k hk
  have small (e : Cell) (he : e ∈ t') : size e ≤ k := (Finset.le_sup (f := size) he).trans hk
  have : (Measure.pi fun _ : Link (2*k+1+1) => ν).IsMulRightInvariant := haar_right _
  have q := tilt_move (Measure.pi fun _ : Link (2*k+1+1) => ν) (WilsonMirror.energy R β)
    (fun l => fill S u (closest l)) (f.comp (unrollMap _))
  rw [← WilsonMirror.law_eq] at q
  rw [torus_integral,torus_integral]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) q
  change f (unroll _ x * fill S u) * Real.exp (load R β B (unroll _ x) -
    load R β B (unroll _ x * fill S u)) = f (unroll _ (x * fun l => fill S u (closest l))) * _
  rw [torus_load R β k hB (fun p hp e he => small e
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,he⟩))) u x]
  congr 1
  exact hf _ _ fun e he => (unroll_move k S u x (small e (Finset.mem_union_left _ he))).symm

/-- The same for complex observables. -/
theorem Limit.move_complex (h : Limit R ν β P) (hB : ∀ e ∈ S, around unit e ⊆ B) (u : S → G)
    {s : Finset Cell} {f : C(Cell → G,ℂ)}
    (hf : ∀ x y : Cell → G, (∀ e ∈ s, x e = y e) → f x = f y) :
    ∫ x, Real.exp (load R β B x - load R β B (x * fill S u)) • f (x * fill S u) ∂P =
      ∫ x, f x ∂P := by
  have := h.prob
  have c := load_cont R β B
  have i := cont_int (P := P) f.continuous
  have j := cont_int (P := P) (f := fun x =>
    Real.exp (load R β B x - load R β B (x * fill S u)) • f (x * fill S u)) (by fun_prop)
  have a := h.move hB u (s := s) (f := ⟨fun x => (f x).re,by fun_prop⟩)
    fun x y q => congrArg Complex.re (hf x y q)
  have b := h.move hB u (s := s) (f := ⟨fun x => (f x).im,by fun_prop⟩)
    fun x y q => congrArg Complex.im (hf x y q)
  refine Complex.ext ?_ ?_
  · refine (integral_re j).symm.trans (Eq.trans ?_ (a.trans (integral_re i)))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (Real.exp _ • f (x * fill S u)).re = (f (x * fill S u)).re * _
    rw [Complex.real_smul,Complex.re_ofReal_mul,mul_comm]
  refine (integral_im j).symm.trans (Eq.trans ?_ (b.trans (integral_im i)))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (Real.exp _ • f (x * fill S u)).im = (f (x * fill S u)).im * _
  rw [Complex.real_smul,Complex.im_ofReal_mul,mul_comm]

end

/-! ## Averages over the links of S -/

section
variable [Extra]
variable {G : Type}

/-- The configuration x with the group elements g on the links of S. -/
def place (S : Finset Cell) (g : S → G) (x : Cell → G) : Cell → G := fun e =>
  if h : e ∈ S then g ⟨e,h⟩ else x e

variable {S : Finset Cell}

theorem place_here (g : S → G) (x : Cell → G) (e : S) : place S g x e.1 = g e := dite_eq_left e.2

theorem place_away (g : S → G) (x : Cell → G) {e : Cell} (h : e ∉ S) : place S g x e = x e :=
  dite_eq_right h

theorem place_place (g u : S → G) (x : Cell → G) : place S g (place S u x) = place S g x := by
  funext e
  by_cases h : e ∈ S <;> simp [place,h]

theorem place_congr (g : S → G) {x y : Cell → G} {e : Cell} (h : x e = y e) :
    place S g x e = place S g y e := by
  by_cases k : e ∈ S <;> simp [place,k,h]

theorem place_move [Group G] (u : S → G) (x : Cell → G) :
    place S (part S x * u) x = x * fill S u := by
  funext e
  by_cases h : e ∈ S <;> simp [place,fill,part,h]

theorem place_cont [TopologicalSpace G] (S : Finset Cell) :
    Continuous fun p : (Cell → G) × (S → G) => place S p.2 p.1 := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ S
  · simp only [place,h,dite_true]
    fun_prop
  simp only [place,h,dite_false]
  fun_prop

end

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (β : ℝ) (ν : Measure G) [IsProbabilityMeasure ν]
  (S : Finset Cell) (B : Finset ((Axis → ℤ) × Plane))

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem renew_cont (F : C(Cell → G,ℂ)) :
    Continuous (Function.uncurry fun (x : Cell → G) (g : S → G) =>
      Real.exp (load R β B x - load R β B (place S g x)) • F (place S g x)) := by
  have c := load_cont R β B
  have d := place_cont (G := G) S
  exact ((c.comp continuous_fst).sub (c.comp d)).rexp.smul (F.continuous.comp d)

/-- The average of F over the links of S with the weight of the plaquettes in B, divided by
that weight at the given configuration. -/
def renew (F : C(Cell → G,ℂ)) : C(Cell → G,ℂ) :=
  ⟨fun x => ∫ g, Real.exp (load R β B x - load R β B (place S g x)) • F (place S g x)
      ∂Measure.pi fun _ : S => ν,by
    have b := continuous_parametric_integral_of_continuous
      (μ := Measure.pi fun _ : S => ν) (renew_cont R β S B F) isCompact_univ
    simpa only [Measure.restrict_univ] using b⟩

theorem renew_apply (F : C(Cell → G,ℂ)) (x : Cell → G) : renew R β ν S B F x =
    ∫ g, Real.exp (load R β B x - load R β B (place S g x)) • F (place S g x)
      ∂Measure.pi fun _ : S => ν := rfl

variable {S B}

/-- The average depends on the same links and on those of the plaquettes in B. -/
theorem renew_uses {F : C(Cell → G,ℂ)} {s : Finset Cell}
    (u : ∀ x y : Cell → G, (∀ e ∈ s, x e = y e) → F x = F y) {x y : Cell → G}
    (h : ∀ e ∈ s ∪ B.biUnion (grid unit).links, x e = y e) :
    renew R β ν S B F x = renew R β ν S B F y := by
  have b : ∀ p ∈ B, ∀ e ∈ (grid unit).links p, x e = y e := fun p hp e he =>
    h e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,he⟩))
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change Real.exp _ • F _ = Real.exp _ • F _
  rw [load_local R β b,load_local R β (x := place S g x) (y := place S g y)
      fun p hp e he => place_congr g (b p hp e he),
    u (place S g x) (place S g y) fun e he =>
      place_congr g (h e (Finset.mem_union_left _ he))]

/-- The average at a configuration in which the links of S have been replaced. -/
theorem renew_place (F : C(Cell → G,ℂ)) (g : S → G) (x : Cell → G) :
    Real.exp (load R β B x - load R β B (place S g x)) • renew R β ν S B F (place S g x) =
      renew R β ν S B F x := by
  rw [renew_apply,renew_apply,← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change Real.exp _ • Real.exp _ • F _ = _
  rw [place_place,smul_smul,← Real.exp_add]
  congr 2
  ring

variable [ν.IsHaarMeasure]

/-- The average written with factors on the links of S. -/
theorem renew_move (F : C(Cell → G,ℂ)) (x : Cell → G) : renew R β ν S B F x =
    ∫ u, Real.exp (load R β B x - load R β B (x * fill S u)) • F (x * fill S u)
      ∂Measure.pi fun _ : S => ν := by
  have a := integral_mul_left_eq_self (μ := Measure.pi fun _ : S => ν)
    (fun g => Real.exp (load R β B x - load R β B (place S g x)) • F (place S g x)) (part S x)
  simp only [place_move] at a
  exact a.symm

end

/-! ## Averages at later times keep the state -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {S : Finset Cell}
  {B : Finset ((Axis → ℤ) × Plane)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Observables of the times up to 0 do not see factors on links at later times. -/
theorem reflect_move (late : ∀ e ∈ S, 1 ≤ e.1 0) (u : S → G) (x : Cell → G) {e : Cell}
    (he : 0 ≤ e.1 0) : reflect (x * fill S u) e = reflect x e := by
  have k : (x * fill S u) (flip e) = x (flip e) := by
    have a : flip e ∉ S := fun m => by
      have := late _ m
      simp only [flip,Function.update_self] at this
      split_ifs at this <;> omega
    rw [Pi.mul_apply,fill,dite_eq_right a,mul_one]
  simp only [reflect,k]

/-- **Averaging over links at times later than zero does not change the state of an
observable.** -/
theorem Realizes.renewed (r : Realizes P vec T) (h : Limit R ν β P)
    (hB : ∀ e ∈ S, around WilsonInfinite.unit e ⊆ B) (late : ∀ e ∈ S, 1 ≤ e.1 0)
    (F E : Half G) (hE : ∀ x, E.1 x = renew R β ν S B F.1 x) : vec E = vec F := by
  classical
  have := h.prob
  have c := reflect_cont (G := G)
  have d := load_cont R β B
  refine r.dense.eq_of_inner_right ℂ fun K => ?_
  rw [r.pairing,r.pairing]
  obtain ⟨t,ut,k⟩ := K.2
  obtain ⟨s,_,v⟩ := F.2
  let f : C(Cell → G,ℂ) := ⟨fun x => conj (K.1 (reflect x)) * F.1 x,by fun_prop⟩
  have hf : ∀ x y : Cell → G, (∀ e ∈ t.image flip ∪ s, x e = y e) → f x = f y := by
    intro x y q
    change conj (K.1 (reflect x)) * F.1 x = conj (K.1 (reflect y)) * F.1 y
    rw [v x y fun e he => q e (Finset.mem_union_right _ he),k (reflect x) (reflect y) fun e he => by
      have w := q _ (Finset.mem_union_left _ (Finset.mem_image_of_mem flip he))
      simp only [reflect,w]]
  -- each choice of the factors leaves the pairing alone
  have each (u : S → G) : ∫ x, conj (K.1 (reflect x)) *
      (Real.exp (load R β B x - load R β B (x * fill S u)) • F.1 (x * fill S u)) ∂P =
        ∫ x, f x ∂P := by
    refine Eq.trans ?_ (h.move_complex hB u hf)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (K.1 (reflect x)) * (Real.exp _ • F.1 (x * fill S u)) =
      Real.exp _ • (conj (K.1 (reflect (x * fill S u))) * F.1 (x * fill S u))
    rw [k (reflect (x * fill S u)) (reflect x) fun e he => reflect_move late u x (ut e he),
      mul_smul_comm]
  have fc := fill_cont (G := G) S
  have b : Continuous (Function.uncurry fun (x : Cell → G) (u : S → G) =>
      conj (K.1 (reflect x)) *
        (Real.exp (load R β B x - load R β B (x * fill S u)) • F.1 (x * fill S u))) := by
    unfold Function.uncurry
    fun_prop
  have swap := integral_integral_swap (μ := P) (ν := Measure.pi fun _ : S => ν)
    (b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [each,integral_const,probReal_univ,one_smul] at swap
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) swap
  change conj (K.1 (reflect x)) * E.1 x = _
  rw [hE,renew_move]
  exact (integral_const_mul _ _).symm

end
end
end Theory.WilsonVacuum
