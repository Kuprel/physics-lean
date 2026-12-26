import CheckWilson
import math.WilsonComparison

/-!
# Reflection planes for the four-dimensional Wilson law

Reflection reverses the oriented time links. It preserves both the
product Haar law and the Wilson action, including wraparound faces.
A plaquette meeting one open half uses no links of the other open
half. Given the spatial links on the two boundary planes, the
resampled value of an observable is therefore a function of those
planes alone. This yields site reflection positivity at any real
coupling on an even torus.

Two estimates on that variance follow. One uses alternate distance
layers. The other deletes the time plaquettes crossing one seam and
keeps the far plane, with the loss explicit in the lattice size.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Mirror
open Wilson
open scoped Classical
variable {l : ℕ+}

abbrev Link (l : ℕ+) := Site l × Axis
abbrev Face (l : ℕ+) := Site l × Directions

def unitStep (l : ℕ+) (i : Axis) : Site l := Pi.single i 1

theorem single_site (i : Axis) : (Pi.single i 1 : Site l) = unitStep l i := rfl

theorem lower_spatial {i j : Axis} (h : i < j) : i ≠ timeAxis := by
  have b : j ≤ timeAxis := Fin.le_last _
  exact ne_of_lt (lt_of_lt_of_le h b)

theorem twice (x : Site l) : timeMirror (timeMirror x) = x := by
  funext i
  by_cases h : i = timeAxis <;> simp [timeMirror,h]

theorem spatial (x : Site l) {i : Axis} (hi : i ≠ timeAxis) :
    timeMirror (x + unitStep l i) = timeMirror x + unitStep l i := by
  funext j
  by_cases e : j = timeAxis
  · subst j
    simp [timeMirror,unitStep,Pi.single_eq_of_ne hi.symm]
  · simp [timeMirror,e]

theorem forward (x : Site l) :
    timeMirror (x + unitStep l timeAxis) = timeMirror x - unitStep l timeAxis := by
  funext j
  by_cases e : j = timeAxis
  · subst j
    simp [timeMirror,unitStep,sub_eq_add_neg,add_comm]
  · simp [timeMirror,e,unitStep,Pi.single_eq_of_ne e]

theorem backward (x : Site l) :
    timeMirror (x - unitStep l timeAxis) = timeMirror x + unitStep l timeAxis := by
  have a := forward (x - unitStep l timeAxis)
  rw [sub_add_cancel] at a
  exact (eq_sub_iff_add_eq.mp a).symm

/-- A temporal bond is pulled back from the time just before
the reflected site and is traversed backwards. -/
def origin (j : Axis) (x : Site l) : Site l :=
  if j = timeAxis then timeMirror x - unitStep l j else timeMirror x

theorem twice_origin (j : Axis) (x : Site l) :
    origin j (origin j x) = x := by
  by_cases h : j = timeAxis
  · subst j
    simp only [origin,ite_true,backward,twice,add_sub_cancel_right]
  · simp only [origin,ite_eq_right h,twice]

def bonds (l : ℕ+) : Link l ≃ Link l where
  toFun e := (origin e.2 e.1,e.2)
  invFun e := (origin e.2 e.1,e.2)
  left_inv e := Prod.ext (twice_origin _ _) rfl
  right_inv e := Prod.ext (twice_origin _ _) rfl

def faces (l : ℕ+) : Face l ≃ Face l where
  toFun p := (origin p.2.val.2 p.1,p.2)
  invFun p := (origin p.2.val.2 p.1,p.2)
  left_inv p := Prod.ext (twice_origin _ _) rfl
  right_inv p := Prod.ext (twice_origin _ _) rfl

theorem mirror_link (U : Configuration g l) (e : Link l) :
    timeMirrorLinks U e =
      if e.2 = timeAxis then (U (bonds l e))⁻¹ else U (bonds l e) := by
  rcases e with ⟨x,i⟩
  by_cases h : i = timeAxis <;> simp [timeMirrorLinks,bonds,origin,h,unitStep]

theorem twice_links (U : Configuration g l) :
    timeMirrorLinks (timeMirrorLinks U) = U := by
  funext e
  have a : bonds l (bonds l e) = e := Prod.ext (twice_origin _ _) rfl
  have b : (bonds l e).2 = e.2 := rfl
  rw [mirror_link,mirror_link U (bonds l e),a,b]
  split <;> simp

def reversal (g : GaugeGroup) (l : ℕ+) : C(Configuration g l,Configuration g l) :=
  ⟨timeMirrorLinks,by
    refine continuous_pi fun e => ?_
    simp only [mirror_link]
    by_cases h : e.2 = timeAxis
    · simp only [ite_eq_left h]; exact (continuous_apply _).inv
    · simp only [ite_eq_right h]; exact continuous_apply _⟩

theorem trace_rotate (a b c d : g.image) :
    (colour g).trace (d * (b⁻¹ * (c⁻¹ * (a⁻¹)⁻¹))) =
    (colour g).trace (c * (b * (d⁻¹ * a⁻¹))) := by
  rw [← (colour g).inverse (c * (b * (d⁻¹ * a⁻¹)))]
  simp only [mul_inv_rev,inv_inv,mul_assoc]
  simpa only [mul_assoc] using (colour g).cyclic (d * (b⁻¹ * c⁻¹)) a

theorem reflected_trace (U : Configuration g l) (x : Site l) {i j : Axis} (h : i < j) :
    (colour g).trace (plaquette (timeMirrorLinks U) x i j) =
    (colour g).trace (plaquette U (origin j x) i j) := by
  have hi := lower_spatial h
  by_cases hj : j = timeAxis
  · subst j
    let y := timeMirror x - unitStep l timeAxis
    have e : timeMirror x + unitStep l i - unitStep l timeAxis = y + unitStep l i := by
      dsimp [y]; abel
    have k : y + unitStep l timeAxis = timeMirror x := sub_add_cancel _ _
    have r := trace_rotate (g := g) (U (y,timeAxis)) (U (y + unitStep l i,timeAxis))
      (U (y,i)) (U (y + unitStep l timeAxis,i))
    rw [k] at r
    simp only [plaquette,timeMirrorLinks,ite_eq_right hi,ite_true,origin,single_site,spatial x hi,
      forward,e,sub_add_cancel]
    exact r
  · simp only [plaquette,timeMirrorLinks,ite_eq_right hi,ite_eq_right hj,origin,single_site,spatial x hi,
      spatial x hj]

/-- The real action, before multiplication by the bare parameter. -/
def cost (U : Configuration g l) (p : Face l) :=
  1 - (colour g).trace (plaquette U p.1 p.2.val.1 p.2.val.2)

theorem energy (U : Configuration g l) : wilsonEnergy U = ∑ p, cost U p := by
  simp only [wilsonEnergy,cost,WilsonTransfer.Colour.trace,Fintype.card_fin]
  rfl

theorem reflected_energy (U : Configuration g l) :
    wilsonEnergy (timeMirrorLinks U) = wilsonEnergy U := by
  rw [energy,energy,← (faces l).sum_comp (cost U)]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg (fun t : ℝ => 1-t) (reflected_trace U p.1 p.2.property)

/-- The same relabelling of all sites preserves both orientations. -/
def slide (b : Site l) : Link l ≃ Link l where
  toFun e := (e.1 + b,e.2)
  invFun e := (e.1 - b,e.2)
  left_inv e := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv e := Prod.ext (sub_add_cancel _ _) rfl

def slideFace (b : Site l) : Face l ≃ Face l where
  toFun p := (p.1 + b,p.2)
  invFun p := (p.1 - b,p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl

def shifted (g : GaugeGroup) (b : Site l) : C(Configuration g l,Configuration g l) :=
  ⟨fun U e => U (slide b e),continuous_pi fun e => continuous_apply _⟩

theorem shifted_energy (U : Configuration g l) (b : Site l) :
    wilsonEnergy (shifted g b U) = wilsonEnergy U := by
  rw [energy,energy,← (slideFace b).sum_comp (cost U)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have a (i : Axis) : p.1 + Pi.single i 1 + b = p.1 + b + Pi.single i 1 := add_right_comm _ _ _
  simp only [cost,plaquette,shifted,ContinuousMap.coe_mk,slide,slideFace,Equiv.coe_fn_mk,a]

section
/-- Spatial links at times zero and T belong to the separating walls.
The time links based at zero already belong to the positive interior. -/
def height (x : Site l) := (x timeAxis).val
def front (l : ℕ+) (T : ℕ) : Set (Link l) :=
  {e | height e.1 < T ∧ (0 < height e.1 ∨ e.2 = timeAxis)}
def walls (l : ℕ+) (T : ℕ) : Set (Link l) :=
  {e | e.2 ≠ timeAxis ∧ (height e.1 = 0 ∨ height e.1 = T)}

theorem outside (l : ℕ+) (T : ℕ) : walls l T ⊆ (front l T)ᶜ := by
  rintro _ ⟨a,b⟩ ⟨c,d⟩
  have := d.resolve_right a
  rcases b with e|e <;> omega

theorem interior (T : ℕ) (x : Site l) (i : Axis) (h₀ : 0 < height x) (ht : height x < T) :
    (x,i) ∈ front l T := ⟨ht,Or.inl h₀⟩

theorem spatial_closed (T : ℕ) (x : Site l) {i : Axis} (h : i ≠ timeAxis) :
    (x,i) ∈ front l T ∪ walls l T ↔ height x ≤ T := by
  simp only [mem_union,front,walls,mem_ofPred_eq,h,or_false,ne_eq,not_false_eq_true,true_and]
  omega

theorem temporal_closed (T : ℕ) (x : Site l) :
    (x,timeAxis) ∈ front l T ∪ walls l T ↔ height x < T := by
  simp [front,walls]

theorem time_spatial (x : Site l) {i : Axis} (hi : i ≠ timeAxis) :
    height (x + unitStep l i) = height x := by
  simp [height,unitStep,Pi.single_eq_of_ne hi.symm]

variable {T : ℕ}

theorem half_positive (h : l.val = 2*T) : 0 < T := by
  have := l.pos
  omega

theorem height_step (h : l.val = 2*T) (x : Site l) :
    height (x + unitStep l timeAxis) = height x + 1 ∨
    (height (x + unitStep l timeAxis) = 0 ∧ height x + 1 = l.val) := by
  have p := half_positive h
  have a := ZMod.val_lt (x timeAxis)
  have m := ZMod.val_one'' (n := l.val) (by omega)
  simp only [height,Pi.add_apply,unitStep,Pi.single_eq_same]
  by_cases b : (x timeAxis).val + 1 < l.val
  · left
    rw [ZMod.val_add_of_lt (by rwa [m]),m]
  · right
    rw [ZMod.val_add_of_le (by rw [m]; omega),m]
    omega

theorem mirror_height (x : Site l) :
    height (timeMirror x) = if height x = 0 then 0 else l.val - height x := by
  simp only [height,timeMirror,ite_true,ZMod.neg_val,ZMod.val_eq_zero]

theorem fixed_site (h : l.val = 2*T) (x : Site l) (e : height x = 0 ∨ height x = T) :
    timeMirror x = x := by
  funext i
  by_cases a : i = timeAxis
  · subst i
    apply ZMod.val_injective
    change height (timeMirror x) = height x
    rw [mirror_height]
    split <;> omega
  · simp [timeMirror,a]

theorem fixed_walls (h : l.val = 2*T) (U : Configuration g l) :
    EqOn (timeMirrorLinks U) U (walls l T) := by
  rintro ⟨x,i⟩ ⟨a,b⟩
  change i ≠ timeAxis at a
  simp only [timeMirrorLinks,ite_eq_right a,fixed_site h x b]

end

section
variable {T : ℕ}

theorem back_time (h : l.val = 2*T) (x : Site l) (hx : height x < T) :
    T ≤ height (origin timeAxis x) := by
  let y := timeMirror x - unitStep l timeAxis
  have p := half_positive h
  have a := height_step h y
  rw [show y + unitStep l timeAxis = timeMirror x from sub_add_cancel _ _,mirror_height] at a
  simp only [origin,ite_true]
  change T ≤ height y
  split at a <;> omega

theorem back (h : l.val = 2*T) (e : Link l) (f : e ∈ front l T ∪ walls l T) :
    bonds l e ∈ (front l T)ᶜ := by
  rcases e with ⟨x,i⟩
  by_cases z : i = timeAxis
  · subst i
    have t := back_time h x ((temporal_closed T x).mp f)
    exact fun j => (not_lt.mpr t) j.1
  · have t := (spatial_closed T x z).mp f
    intro j
    change height (origin i x) < T ∧ (0 < height (origin i x) ∨ i = timeAxis) at j
    have e := j.2.resolve_right z
    have t' := j.1
    rw [show origin i x = timeMirror x from ite_eq_right z,mirror_height] at e t'
    split at e <;> split at t' <;> omega

theorem reversed_uses (h : l.val = 2*T) {U V : Configuration g l}
    (e : EqOn U V (front l T)ᶜ) :
    EqOn (timeMirrorLinks U) (timeMirrorLinks V) (front l T ∪ walls l T) := by
  intro i hi
  rw [mirror_link,mirror_link,e (back h i hi)]

end

section
def boundary (p : Face l) : Set (Link l) :=
  let x := p.1
  let i := p.2.val.1
  let j := p.2.val.2
  {e | e = (x,i) ∨ e = (x + unitStep l i,j) ∨ e = (x + unitStep l j,i) ∨ e = (x,j)}

theorem boundary_uses (p : Face l) {U V : Configuration g l} (u : EqOn U V (boundary p)) :
    cost U p = cost V p := by
  unfold cost plaquette
  rw [u (show (p.1,p.2.val.1) ∈ boundary p from Or.inl rfl),
      u (show (p.1 + Pi.single p.2.val.1 1,p.2.val.2) ∈ boundary p from Or.inr (Or.inl rfl)),
      u (show (p.1 + Pi.single p.2.val.2 1,p.2.val.1) ∈ boundary p from Or.inr (Or.inr (Or.inl rfl))),
      u (show (p.1,p.2.val.2) ∈ boundary p from Or.inr (Or.inr (Or.inr rfl)))]

variable {T : ℕ}

theorem front_spatial (x : Site l) {i : Axis} (hi : i ≠ timeAxis) :
    (x,i) ∈ front l T ↔ height x < T ∧ 0 < height x := by
  simp [front,hi]

theorem front_temporal (x : Site l) :
    (x,timeAxis) ∈ front l T ↔ height x < T := by
  simp [front]

/-- Each square meeting the positive interior lies in the closed
positive half. This includes both kinds of squares next to a wall,
even when there are just two time slices. -/
theorem no_cross (h : l.val = 2*T) (p : Face l) (e : (boundary p ∩ front l T).Nonempty) :
    boundary p ⊆ front l T ∪ walls l T := by
  rcases p with ⟨x,⟨⟨i,j⟩,hij⟩⟩
  change i < j at hij
  have hi := lower_spatial hij
  obtain ⟨a,ha,ea⟩ := e
  simp only [boundary,mem_ofPred_eq] at ha
  by_cases z : j = timeAxis
  · subst j
    have p := half_positive h
    have b := height_step h x
    have hx : height x < T := by
      rcases ha with rfl|rfl|rfl|rfl <;>
        simp only [front_spatial _ hi,front_temporal,time_spatial x hi] at ea <;> omega
    intro t ht
    simp only [boundary,mem_ofPred_eq] at ht
    rcases ht with rfl|rfl|rfl|rfl <;>
      simp only [spatial_closed _ _ hi,temporal_closed,time_spatial x hi] <;> omega
  · have hx : height x < T := by
      rcases ha with rfl|rfl|rfl|rfl <;>
        simp only [front_spatial _ hi,front_spatial _ z,time_spatial x hi,time_spatial x z] at ea <;>
        exact ea.1
    intro t ht
    simp only [boundary,mem_ofPred_eq] at ht
    rcases ht with rfl|rfl|rfl|rfl <;>
      simp only [spatial_closed _ _ hi,spatial_closed _ _ z,time_spatial x hi,time_spatial x z] <;>
      exact hx.le

end

section
open WilsonResampling
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

def action (g : GaugeGroup) (l : ℕ+) (β : ℝ) (p : Face l) :
    C(Configuration g l,ℝ) :=
  ⟨fun U => β * cost U p,continuous_const.mul (continuous_const.sub
    ((WilsonPublicCheck.colour g).cont_trace.comp (by unfold plaquette; fun_prop)))⟩

theorem action_uses (g : GaugeGroup) (l : ℕ+) (β : ℝ) (p : Face l) :
    Uses (boundary p) (action g l β p) := by
  intro U V h
  exact congrArg (fun x : ℝ => β * x) (boundary_uses p h)

theorem weight (U : Configuration g l) (β : ℝ) :
    density (action g l β) U = Real.exp (-β * wilsonEnergy U) := by
  simp only [density,action,ContinuousMap.coe_mk,← Finset.mul_sum,energy,neg_mul]

theorem weight_reversed (β : ℝ) (U : Configuration g l) :
    density (action g l β) (reversal g l U) = density (action g l β) U := by
  rw [weight,weight]
  exact congrArg (fun e => Real.exp (-β * e)) (reflected_energy U)

theorem weight_shifted (β : ℝ) (b : Site l) (U : Configuration g l) :
    density (action g l β) (shifted g b U) = density (action g l β) U := by
  rw [weight,weight,shifted_energy]

theorem front_local {T : ℕ} (h : l.val = 2*T) (g : GaugeGroup) (β : ℝ) :
    LocalRatio (density (action g l β)) (front l T) (front l T ∪ walls l T) :=
  density_ratio (action_uses g l β) (no_cross h)

abbrev productLaw (l : ℕ+) (ν : Measure g.image) : Measure (Configuration g l) :=
  Measure.pi fun _ => ν

theorem law_eq (l : ℕ+) (β : ℝ) (ν : Measure g.image) :
    wilsonLaw g l β ν = tilt (productLaw l ν) (density (action g l β)) := by
  simp only [wilsonLaw,tilt,productLaw,weight]

end

section
open WilsonResampling

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

theorem reversal_prior (l : ℕ+) :
    MeasurePreserving (reversal g l) (productLaw l ν) (productLaw l ν) := by
  have := compact g
  have := countable g
  let A : Set (Link l) := {e | e.2 = timeAxis}
  have k := (reverse_haar ν A).comp (rearrange_haar ν (bonds l))
  have eq : ⇑(reversal g l) =
      (fun U : Configuration g l => fun i => @ite _ (i ∈ A) (Classical.propDecidable _) (U i)⁻¹ (U i)) ∘
        (rearrange (G := g.image) (bonds l)) := by
    funext U e
    by_cases h : e.2 = timeAxis <;>
      simp [reversal,mirror_link,A,rearrange,h]
  rw [eq]
  exact k

theorem reversal_law (l : ℕ+) (β : ℝ) :
    MeasurePreserving (reversal g l) (wilsonLaw g l β ν) (wilsonLaw g l β ν) := by
  have := compact g
  have := countable g
  rw [law_eq]
  exact tilt_preserving _ _ _ (reversal_prior ν l) (weight_reversed β)

theorem shift_law (b : Site l) (β : ℝ) :
    MeasurePreserving (shifted g b) (wilsonLaw g l β ν) (wilsonLaw g l β ν) := by
  have := compact g
  have := countable g
  rw [law_eq]
  exact tilt_preserving _ _ _ (rearrange_haar ν (slide b)) (weight_shifted β b)

theorem reflection_positive (β : ℝ) {T : ℕ} (h : l.val = 2*T)
    (f : C(Configuration g l,ℂ))
    (u : ∀ U V, EqOn U V (front l T ∪ walls l T) → f U = f V) :
    0 ≤ WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) f f := by
  have := compact g
  have := countable g
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right (productLaw l ν)
  rw [law_eq]
  exact reflected_complex _ _ (density_pos _) (front_local h g β) (outside l T) (fixed_walls h)
    twice_links (tilt_invariant _ _ _ (reversal_prior ν l) (weight_reversed β)) f u
    (fun U V e => u _ _ (reversed_uses h e))

end

end Mirror

end
end WilsonPublicCheck

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Mirror
open Wilson
open scoped Classical
variable {l : ℕ+}

open WilsonResampling
variable {K : ℕ}

/-- Number of time steps to the nearer of the two reflection planes. -/
def gapTo (l : ℕ+) (K t : ℕ) :=
  min (min t (l.val-t)) ((K-t)+(t-K))

def layers (l : ℕ+) (K : ℕ) (e : Link l) := gapTo l K (height e.1)

theorem neighbour (h : l.val = 2*K) (x : Site l) :
    gapTo l K (height (x + unitStep l timeAxis)) ≤ gapTo l K (height x) + 1 ∧
    gapTo l K (height x) ≤ gapTo l K (height (x + unitStep l timeAxis)) + 1 := by
  have j := height_step h x
  unfold gapTo
  omega

theorem in_face (p : Face l) (e : Link l) (i : e ∈ boundary p) :
    height e.1 = height p.1 ∨ height e.1 = height (p.1 + unitStep l timeAxis) := by
  have a (k : Axis) : height (p.1 + unitStep l k) = height p.1 ∨
      height (p.1 + unitStep l k) = height (p.1 + unitStep l timeAxis) := by
    by_cases b : k = timeAxis
    · rw [b]; exact Or.inr rfl
    exact Or.inl (time_spatial _ b)
  simp only [boundary,mem_ofPred_eq] at i
  rcases i with rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact a _
  · exact a _
  · exact Or.inl rfl

theorem layers_slow (h : l.val = 2*K) : Slow (layers l K) boundary := by
  intro p e i f j
  have b := neighbour h p.1
  unfold layers
  rcases in_face p e i with k|k <;> rcases in_face p f j with u|u <;> rw [k,u] <;> omega

theorem first_layer (l : ℕ+) (K : ℕ) : walls l K ⊆ inside (layers l K) 0 := by
  rintro e ⟨_,b⟩
  change gapTo l K (height e.1) ≤ 0
  unfold gapTo
  omega

theorem in_bulk (h : l.val = 2*K) (e : Link l) {n : ℕ}
    (a : n < height e.1) (b : height e.1 + n < K) :
    e ∈ bulk (layers l K) n := by
  change n < gapTo l K (height e.1)
  unfold gapTo
  omega

section
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

def costAt (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ)
    (K n : ℕ) (a : ℝ) (y : C(Configuration g l,ℂ)) : ℝ :=
  let e := action g l β
  let d := layers l K
  let μ := productLaw l ν
  waveCost μ e d n a (realPart y) + waveCost μ e d n a (imagPart y)

theorem compare_wall (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) (h : l.val = 2*K) (n : ℕ) (a : ℝ) (y : C(Configuration g l,ℂ))
    (v : ∀ U V, EqOn U V (front l K) → y U = y V)
    (b : ∀ U V, EqOn U V (bulk (layers l K) n) → y U = y V) :
    Real.cosh (n*a)^2 * wallVariance (productLaw l ν) (density (action g l β)) (density_pos _)
      (front l K) y ≤ costAt ν β K n a y := by
  let μ := productLaw l ν
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  have u := action_uses g l β
  have e := front_local h g β
  have q := layers_slow h
  have c := first_layer l K
  have r : Uses (front l K ∪ walls l K) (realPart y) :=
    fun U V i => congrArg Complex.re (v U V (i.mono subset_union_left))
  have j : Uses (front l K ∪ walls l K) (imagPart y) :=
    fun U V i => congrArg Complex.im (v U V (i.mono subset_union_left))
  have r' : Uses (bulk (layers l K) n) (realPart y) :=
    fun U V i => congrArg Complex.re (b U V i)
  have j' : Uses (bulk (layers l K) n) (imagPart y) :=
    fun U V i => congrArg Complex.im (b U V i)
  simp only [wallVariance,mul_add]
  exact add_le_add (compression_walls μ u q e c r r' a)
    (compression_walls μ u q e c j j' a)

end

/-- Include the initial spatial wall in the update, and keep
the opposite spatial wall fixed. -/
def firstHalf (l : ℕ+) (K : ℕ) : Set (Link l) := {u | height u.1 < K}
def remote (l : ℕ+) (K : ℕ) : Set (Link l) :=
  {u | u.2 ≠ timeAxis ∧ height u.1 = K}

theorem half_subset (l : ℕ+) (K : ℕ) : firstHalf l K ⊆ (remote l K)ᶜ :=
  fun _ i j => ne_of_lt i j.2

theorem contains_walls (h : l.val = 2*K) :
    walls l K ⊆ firstHalf l K ∪ remote l K := by
  rintro u ⟨b,a|a⟩
  · left
    exact lt_of_eq_of_lt a (half_positive h)
  · exact Or.inr ⟨b,a⟩

def seam (l : ℕ+) (K : ℕ) := cut (boundary (l := l)) (firstHalf l K) (remote l K)

/-- Only the time-like faces with final time zero cross the cut. -/
theorem on_seam (h : l.val = 2*K) {p : Face l} (a : p ∈ seam l K) :
    height p.1 + 1 = l.val ∧ p.2.val.2 = timeAxis := by
  have b := (Finset.mem_filter.mp a).2
  have j : ¬ (boundary p ∩ front l K).Nonempty := by
    intro e
    apply b.2
    exact (no_cross h p e).trans (union_subset (fun _ i => Or.inl i.1) (contains_walls h))
  obtain ⟨⟨u,hu,eu⟩,c⟩ := b
  rcases p with ⟨x,⟨⟨i,k⟩,hik⟩⟩
  change i < k at hik
  change height u.1 < K at eu
  simp only [boundary,mem_ofPred_eq] at hu
  have hi := lower_spatial hik
  by_cases t : k = timeAxis
  · subst k
    have e : ¬ height x < K :=
      fun z => j ⟨(x,timeAxis),Or.inr (Or.inr (Or.inr rfl)),z,Or.inr rfl⟩
    have q := height_step h x
    refine ⟨?_,rfl⟩
    change height x + 1 = _
    rcases hu with rfl|rfl|rfl|rfl <;>
      (try simp only [time_spatial x hi] at eu) <;> omega
  · exfalso
    have e : height x < K := by
      rcases hu with rfl|rfl|rfl|rfl <;>
        simpa only [time_spatial x hi,time_spatial x t] using eu
    apply c
    intro v hv
    left
    change height v.1 < K
    simp only [boundary,mem_ofPred_eq] at hv
    rcases hv with rfl|rfl|rfl|rfl <;>
      simpa only [time_spatial x hi,time_spatial x t] using e

theorem seam_bound (h : l.val = 2*K) : (seam l K).card ≤ 3 * l.val^3 := by
  let v (p : ↥(seam l K)) : Fin 3 :=
    ⟨p.val.2.val.1.val,by
      have t := p.val.2.property
      rw [(on_seam h p.property).2] at t
      exact t⟩
  let f : ↥(seam l K) → Fin 3 × (Fin 3 → ZMod l.val) :=
    fun p => (v p,fun i => p.val.1 i.castSucc)
  have inj : Function.Injective f := by
    intro p q e
    obtain ⟨a,b⟩ := on_seam h p.property
    obtain ⟨c,d⟩ := on_seam h q.property
    apply Subtype.ext
    apply Prod.ext
    · funext i
      induction i using Fin.lastCases with
      | last =>
        apply ZMod.val_injective
        exact Nat.add_right_cancel (a.trans c.symm)
      | cast j => exact congrFun (congrArg Prod.snd e) j
    · apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        have t : v p = v q := congrArg Prod.fst e
        exact congrArg (fun i : Fin 3 => i.val) t
      · exact b.trans d.symm
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    using Fintype.card_le_of_injective f inj

theorem face_cost {β : ℝ} (hb : 0 ≤ β) (p : Face l) (U : Configuration g l) :
    0 ≤ action g l β p U ∧ action g l β p U ≤ 2*β := by
  have j := abs_le.mp ((WilsonPublicCheck.colour g).bound (plaquette U p.1 p.2.val.1 p.2.val.2))
  change 0 ≤ β*(1-_) ∧ β*(1-_) ≤ 2*β
  constructor
  · exact mul_nonneg hb (sub_nonneg.mpr j.2)
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [j.1]) hb

section
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

/-- Finite-volume estimate for the physical Wilson action. The exponent
counts only one three-dimensional cut, even for a thick slab. -/
theorem wall_cut (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 2*K) {β : ℝ} (hb : 0 ≤ β)
    {U : Set (Link l)} (t : firstHalf l K ⊆ U) (y : C(Configuration g l,ℂ))
    (z : ∀ X Y, EqOn X Y (front l K ∪ walls l K) → y X = y Y) :
    let μ := productLaw l ν
    let e := action g l β
    let loss := fun S => wallLoss μ (density e) (density_pos _) (front l K) S y
    Real.exp (-(6 * β * (l.val:ℝ)^3)) * loss (remote l K)ᶜ ≤ loss U := by
  let μ := productLaw l ν
  let e := action g l β
  let loss := fun S => wallLoss μ (density e) (density_pos _) (front l K) S y
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  have q : Real.exp (-((seam l K).card * (2*β))) * loss (remote l K)ᶜ ≤ loss (firstHalf l K) :=
    projected_cut_loss μ (action_uses g l β) (front_local h g β) (contains_walls h)
      (half_subset l K) (fun p _ X => (face_cost hb p X).1)
      (fun p _ X => (face_cost hb p X).2) z
  have v : ((seam l K).card : ℝ) ≤ 3 * (l.val:ℝ)^3 := by exact_mod_cast seam_bound h
  have u : Real.exp (-(6*β*(l.val:ℝ)^3)) ≤ Real.exp (-((seam l K).card * (2*β))) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right v hb]
  have n : 0 ≤ loss (remote l K)ᶜ := wallLoss_nonneg μ _ _ _ _ _
  let R := resample μ (density e) (density_pos _) (front l K)
  exact ((mul_le_mul_of_nonneg_right u n).trans q).trans (add_le_add
    (update_mono μ (density e) (density_pos _) t (R (realPart y)))
    (update_mono μ (density e) (density_pos _) t (R (imagPart y))))

end

end Mirror

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Mirror.reflected_energy
#print axioms WilsonPublicCheck.Mirror.shifted_energy
#print axioms WilsonPublicCheck.Mirror.law_eq
#print axioms WilsonPublicCheck.Mirror.reversal_law
#print axioms WilsonPublicCheck.Mirror.shift_law
#print axioms WilsonPublicCheck.Mirror.reflection_positive
#print axioms WilsonPublicCheck.Mirror.compare_wall
#print axioms WilsonPublicCheck.Mirror.seam_bound
#print axioms WilsonPublicCheck.Mirror.wall_cut
