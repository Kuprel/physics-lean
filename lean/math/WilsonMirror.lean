import math.WilsonWalls

/-!
# Site-reflection positivity of the periodic Wilson law

Reflect the four-dimensional periodic lattice in the time coordinate,
which is axis 0. Spatial links move to the opposite time. Time links are
also traversed backwards, so their group element is inverted. The Wilson
action and the product Haar prior are both unchanged.

When the side length is 2H, the times 0 and H are fixed. No plaquette
uses links from both of the open halves they separate. Given the spatial
links at these two times, the two halves are independent and are mirror
images of each other. The reflected square of an observable of one closed
half is therefore the mean square of its conditional average, at any real
coupling.
-/

set_option autoImplicit false

namespace Theory.WilsonMirror
open Theory.WilsonLocal Theory.WilsonTransfer
open Set MeasureTheory WilsonResampling
noncomputable section

/-! ## The reflection -/

section
variable [Extra]
variable {L : ℕ}

/-- The link whose value is read by the reflected configuration at e.
A time link comes from the time step just before the reflected site. -/
def origin (e : Link L) : Link L :=
  (Function.update e.1 0 (if e.2 = 0 then -(e.1 0) - 1 else -(e.1 0)),e.2)

/-- Reversal of the time axis. Time links are inverted. -/
def mirror {G : Type} [Group G] (x : Link L → G) : Link L → G :=
  fun e => if e.2 = 0 then (x (origin e))⁻¹ else x (origin e)

/-- The links of the closed half between the times 0 and H. -/
def upper (H : ℕ) (e : Link L) : Prop :=
  if e.2 = 0 then (e.1 0).val < H else (e.1 0).val ≤ H

/-- The base point of the origin of a link in direction i. -/
def turn (i : Axis) (s : Site L) : Site L :=
  Function.update s 0 (if i = 0 then -(s 0) - 1 else -(s 0))

theorem side_time : side L 0 0 = 1 := Pi.single_eq_same 0 1

theorem side_apart {i k : Axis} (h : k ≠ i) : side L i k = 0 := Pi.single_eq_of_ne h 1

theorem turn_turn (i : Axis) (s : Site L) : turn i (turn i s) = s := by
  funext k
  by_cases e : k = 0
  · subst e
    simp only [turn,Function.update_self]
    split_ifs <;> ring
  · simp [turn,e]

theorem turn_side (i : Axis) (s : Site L) {j : Axis} (h : j ≠ 0) :
    turn i (s + side L j) = turn i s + side L j := by
  funext k
  by_cases e : k = 0
  · subst e
    simp [turn,side_apart h.symm]
  · simp [turn,e]

theorem turn_time (s : Site L) {j : Axis} (h : j ≠ 0) :
    turn j (s + side L 0) = turn 0 s := by
  funext k
  by_cases e : k = 0
  · subst e
    simp only [turn,Function.update_self,ite_eq_right h,ite_true,Pi.add_apply,side_time]
    ring
  · simp [turn,e,side_apart e]

theorem turn_back (s : Site L) {j : Axis} (h : j ≠ 0) :
    turn j s = turn 0 s + side L 0 := by
  funext k
  by_cases e : k = 0
  · subst e
    simp only [turn,Function.update_self,ite_eq_right h,ite_true,Pi.add_apply,side_time]
    ring
  · simp [turn,e,side_apart e]

theorem turn_space (s : Site L) {i j : Axis} (hi : i ≠ 0) (hj : j ≠ 0) :
    turn i s = turn j s := by simp [turn,hi,hj]

/-- Permutation of the links. -/
def links (L : ℕ) : Link L ≃ Link L where
  toFun := origin
  invFun := origin
  left_inv e := Prod.ext (turn_turn e.2 e.1) rfl
  right_inv e := Prod.ext (turn_turn e.2 e.1) rfl

/-- Permutation of the plaquettes. The first direction of a plaquette is
the time direction whenever one of its two directions is. -/
def faces (L : ℕ) : Site L × Plane ≃ Site L × Plane where
  toFun p := (turn p.2.val.1 p.1,p.2)
  invFun p := (turn p.2.val.1 p.1,p.2)
  left_inv _ := Prod.ext (turn_turn _ _) rfl
  right_inv _ := Prod.ext (turn_turn _ _) rfl

theorem second {i j : Axis} (h : i < j) : j ≠ 0 := by
  rintro rfl
  exact Fin.not_lt_zero i h

variable {G : Type} [Group G]

theorem time_link (x : Link L → G) (s : Site L) :
    mirror x (s,0) = (x (turn 0 s,0))⁻¹ := ite_eq_left rfl

theorem space_link (x : Link L → G) (s : Site L) {i : Axis} (h : i ≠ 0) :
    mirror x (s,i) = x (turn i s,i) := ite_eq_right h

theorem mirror_mirror (x : Link L → G) : mirror (mirror x) = x := by
  funext ⟨s,i⟩
  by_cases h : i = 0
  · subst h
    rw [time_link,time_link,turn_turn,inv_inv]
  · rw [space_link _ _ h,space_link _ _ h,turn_turn]

theorem mirror_cont [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (mirror (G := G) (L := L)) := by
  refine continuous_pi fun e => ?_
  by_cases h : e.2 = 0
  · simp only [mirror,ite_eq_left h]
    exact (continuous_apply _).inv
  · simp only [mirror,ite_eq_right h]
    exact continuous_apply _

/-- The reflection as a continuous map. -/
def reversal (L : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    C(Link L → G,Link L → G) := ⟨mirror,mirror_cont⟩

end

/-! ## Invariance of the action -/

section
variable [Extra]
variable {L : ℕ} {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

omit [Extra] in
/-- A plaquette traversed backwards from another corner has the same trace. -/
theorem trace_rotate (a b c d : G) :
    R.trace (a⁻¹ * (d * ((c⁻¹)⁻¹ * b⁻¹))) = R.trace (a * (b * (c⁻¹ * d⁻¹))) := by
  rw [← R.inverse (a⁻¹ * (d * ((c⁻¹)⁻¹ * b⁻¹)))]
  simp only [mul_inv_rev,inv_inv,mul_assoc]
  simpa only [mul_assoc] using R.cyclic (b * (c⁻¹ * d⁻¹)) a

theorem time_face (x : Link L → G) (s : Site L) {j : Axis} (h : j ≠ 0) :
    R.trace (mirror x (s,0) * (mirror x (s + side L 0,j) *
      ((mirror x (s + side L j,0))⁻¹ * (mirror x (s,j))⁻¹))) =
    R.trace (x (turn 0 s,0) * (x (turn 0 s + side L 0,j) *
      ((x (turn 0 s + side L j,0))⁻¹ * (x (turn 0 s,j))⁻¹))) := by
  rw [time_link x s,time_link x (s + side L j),space_link x s h,
    space_link x (s + side L 0) h,turn_time s h,turn_side 0 s h,turn_back s h]
  exact trace_rotate R _ _ _ _

theorem space_face (x : Link L → G) (s : Site L) {i j : Axis} (hi : i ≠ 0) (hj : j ≠ 0) :
    R.trace (mirror x (s,i) * (mirror x (s + side L i,j) *
      ((mirror x (s + side L j,i))⁻¹ * (mirror x (s,j))⁻¹))) =
    R.trace (x (turn i s,i) * (x (turn i s + side L i,j) *
      ((x (turn i s + side L j,i))⁻¹ * (x (turn i s,j))⁻¹))) := by
  rw [space_link x s hi,space_link x (s + side L j) hi,space_link x s hj,
    space_link x (s + side L i) hj,turn_side i s hj,turn_side j s hi,turn_space s hj hi]

theorem face_mirror (x : Link L → G) (p : Site L × Plane) :
    R.trace ((grid (side L)).face p (mirror x)) =
    R.trace ((grid (side L)).face (faces L p) x) := by
  obtain ⟨s,⟨⟨i,j⟩,h⟩⟩ := p
  have hj : j ≠ 0 := second h
  by_cases hi : i = 0
  · subst hi
    exact time_face R x s hj
  · exact space_face R x s hi hj

variable [IsTopologicalGroup G]

/-- The contribution of one plaquette to the action. -/
def energy (β : ℝ) (p : Site L × Plane) : C(Link L → G,ℝ) :=
  ⟨fun x => β * (1 - R.trace ((grid (side L)).face p x)),by
    have c : Continuous ((grid (side L)).face (G := G) p) := by
      unfold Sides.face
      fun_prop
    exact continuous_const.mul (continuous_const.sub (R.cont_trace.comp c))⟩

variable [NeZero L]

theorem weight (β : ℝ) (x : Link L → G) :
    WilsonResampling.density (energy R β) x = (grid (side L)).density R β x := by
  simp only [WilsonResampling.density,energy,ContinuousMap.coe_mk,Sides.density,
    ← Finset.mul_sum,neg_mul]

theorem weight_mirror (β : ℝ) (x : Link L → G) :
    WilsonResampling.density (energy R β) (reversal L G x) =
    WilsonResampling.density (energy R β) x := by
  change Real.exp (-(∑ p, energy R β p (mirror x))) = Real.exp (-(∑ p, energy R β p x))
  rw [← (faces L).sum_comp (fun p => energy R β p x)]
  refine congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun p _ => ?_)
  exact congrArg (fun t : ℝ => β * (1 - t)) (face_mirror R x p)

end

/-! ## The two halves -/

section
variable [Extra]
variable {L : ℕ}

/-- Time coordinate of a site, between 0 and L-1. -/
def height (s : Site L) : ℕ := (s 0).val

/-- Interior links of the upper half. Time links based at time 0 belong
to the interior. -/
def front (L H : ℕ) : Set (Link L) := {e | height e.1 < H ∧ (0 < height e.1 ∨ e.2 = 0)}

/-- Spatial links at the two fixed times. -/
def walls (L H : ℕ) : Set (Link L) := {e | e.2 ≠ 0 ∧ (height e.1 = 0 ∨ height e.1 = H)}

/-- The four links of a plaquette. -/
def edges (p : Site L × Plane) : Set (Link L) :=
  {e | e = (p.1,p.2.val.1) ∨ e = (p.1 + side L p.2.val.1,p.2.val.2) ∨
    e = (p.1 + side L p.2.val.2,p.2.val.1) ∨ e = (p.1,p.2.val.2)}

variable {H : ℕ}

theorem walls_outside : walls L H ⊆ (front L H)ᶜ := by
  rintro _ ⟨a,b⟩ ⟨c,d⟩
  have := d.resolve_right a
  rcases b with e|e <;> omega

theorem front_space (s : Site L) {i : Axis} (h : i ≠ 0) :
    (s,i) ∈ front L H ↔ height s < H ∧ 0 < height s := by simp [front,h]

theorem front_time (s : Site L) : (s,0) ∈ front L H ↔ height s < H := by simp [front]

theorem closed_space (s : Site L) {i : Axis} (h : i ≠ 0) :
    (s,i) ∈ front L H ∪ walls L H ↔ height s ≤ H := by
  simp only [mem_union,front,walls,mem_ofPred_eq,h,or_false,ne_eq,not_false_eq_true,true_and]
  omega

theorem closed_time (s : Site L) :
    (s,0) ∈ front L H ∪ walls L H ↔ height s < H := by simp [front,walls]

/-- The closed half is the interior together with the two walls. -/
theorem closed_upper (e : Link L) (h : upper H e) : e ∈ front L H ∪ walls L H := by
  obtain ⟨s,i⟩ := e
  by_cases k : i = 0
  · subst k
    exact (closed_time s).mpr (by simpa only [upper,height,ite_true] using h)
  · exact (closed_space s k).mpr (by simpa only [upper,height,ite_eq_right k] using h)

theorem height_side (s : Site L) {i : Axis} (h : i ≠ 0) :
    height (s + side L i) = height s := by
  simp [height,side_apart h.symm]

variable [NeZero L]

theorem height_step (hL : L = 2*H) (s : Site L) :
    height (s + side L 0) = height s + 1 ∨
    (height (s + side L 0) = 0 ∧ height s + 1 = L) := by
  have a := ZMod.val_lt (s 0)
  have m : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  simp only [height,Pi.add_apply,side_time]
  by_cases b : (s 0).val + 1 < L
  · left
    rw [ZMod.val_add_of_lt (by rwa [m]),m]
  · right
    rw [ZMod.val_add_of_le (by rw [m]; omega),m]
    omega

theorem height_turn (s : Site L) {i : Axis} (h : i ≠ 0) :
    height (turn i s) = if height s = 0 then 0 else L - height s := by
  simp only [height,turn,ite_eq_right h,Function.update_self,ZMod.neg_val,ZMod.val_eq_zero]

theorem height_back (hL : L = 2*H) (s : Site L) (h : height s < H) :
    H ≤ height (turn 0 s) := by
  have k : (1 : Axis) ≠ 0 := axis10
  have a := height_step hL (turn 0 s)
  rw [← turn_back s k,height_turn s k] at a
  split at a <;> omega

theorem fixed_site (hL : L = 2*H) (s : Site L) (h : height s = 0 ∨ height s = H)
    {i : Axis} (hi : i ≠ 0) : turn i s = s := by
  funext k
  by_cases e : k = 0
  · subst e
    apply ZMod.val_injective
    change height (turn i s) = height s
    rw [height_turn s hi]
    split <;> omega
  · simp [turn,e]

/-- The origins of the closed upper links avoid its interior. -/
theorem origin_outside (hL : L = 2*H) (e : Link L)
    (h : e ∈ front L H ∪ walls L H) : origin e ∈ (front L H)ᶜ := by
  obtain ⟨s,i⟩ := e
  by_cases k : i = 0
  · subst k
    have a := height_back hL s ((closed_time s).mp h)
    exact fun j => (not_lt.mpr a) ((front_time (turn 0 s)).mp j)
  · have a := (closed_space s k).mp h
    intro j
    have b := (front_space (turn i s) k).mp j
    rw [height_turn s k] at b
    split at b <;> omega

/-- A plaquette with a link in the open half lies in the closed half.
This includes the plaquettes next to a wall, even with two time slices. -/
theorem no_cross (hL : L = 2*H) (p : Site L × Plane)
    (h : (edges p ∩ front L H).Nonempty) : edges p ⊆ front L H ∪ walls L H := by
  obtain ⟨s,⟨⟨i,j⟩,hij⟩⟩ := p
  have hj : j ≠ 0 := second hij
  obtain ⟨a,ha,ea⟩ := h
  simp only [edges,mem_ofPred_eq] at ha
  by_cases hi : i = 0
  · subst hi
    have b := height_step hL s
    have hs : height s < H := by
      rcases ha with rfl|rfl|rfl|rfl <;>
        simp only [front_space _ hj,front_time,height_side s hj] at ea <;> omega
    intro t ht
    simp only [edges,mem_ofPred_eq] at ht
    rcases ht with rfl|rfl|rfl|rfl <;>
      simp only [closed_space _ hj,closed_time,height_side s hj] <;> omega
  · have hs : height s < H := by
      rcases ha with rfl|rfl|rfl|rfl <;>
        simp only [front_space _ hi,front_space _ hj,height_side s hi,height_side s hj] at ea <;>
        exact ea.1
    intro t ht
    simp only [edges,mem_ofPred_eq] at ht
    rcases ht with rfl|rfl|rfl|rfl <;>
      simp only [closed_space _ hi,closed_space _ hj,height_side s hi,height_side s hj] <;>
      exact hs.le

variable {G : Type} [Group G]

theorem fixed_walls (hL : L = 2*H) (x : Link L → G) : EqOn (mirror x) x (walls L H) := by
  rintro ⟨s,i⟩ ⟨a,b⟩
  rw [space_link x s a,fixed_site hL s b a]

theorem mirror_uses (hL : L = 2*H) {x y : Link L → G}
    (h : EqOn x y (front L H)ᶜ) :
    EqOn (mirror x) (mirror y) (front L H ∪ walls L H) := by
  intro e he
  simp only [mirror,h (origin_outside hL e he)]

end

/-! ## Reflection of the law -/

section
variable [Extra]
variable {L : ℕ} [NeZero L] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

omit [NeZero L] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem energy_uses (β : ℝ) (p : Site L × Plane) : Uses (edges p) (energy R β p) := by
  intro x y h
  let S := grid (side L)
  have a : x (S.a p) = y (S.a p) := h (Or.inl rfl)
  have b : x (S.b p) = y (S.b p) := h (Or.inr (Or.inl rfl))
  have c : x (S.c p) = y (S.c p) := h (Or.inr (Or.inr (Or.inl rfl)))
  have d : x (S.d p) = y (S.d p) := h (Or.inr (Or.inr (Or.inr rfl)))
  have e : S.face p x = S.face p y := by rw [Sides.face,Sides.face,a,b,c,d]
  exact congrArg (fun g => β * (1 - R.trace g)) e

theorem front_ratio {H : ℕ} (hL : L = 2*H) (β : ℝ) :
    LocalRatio (WilsonResampling.density (energy (L := L) R β)) (front L H)
      (front L H ∪ walls L H) :=
  density_ratio (energy_uses R β) (no_cross hL)

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem law_eq (β : ℝ) :
    law R ν L β = tilt (Measure.pi fun _ : Link L => ν)
      (WilsonResampling.density (energy R β)) := by
  simp only [law,tilt,weight]

/-- The product Haar prior is invariant under a permutation of the links
and under inversion of any set of links. -/
theorem mirror_prior : MeasurePreserving (reversal L G)
    (Measure.pi fun _ : Link L => ν) (Measure.pi fun _ : Link L => ν) := by
  let A : Set (Link L) := {e | e.2 = 0}
  have k := (reverse_haar ν A).comp (rearrange_haar ν (links L))
  have e : ⇑(reversal L G) =
      (fun x : Link L → G => fun i => @ite _ (i ∈ A) (Classical.propDecidable _) (x i)⁻¹ (x i)) ∘
        (rearrange (G := G) (links L)) := by
    funext x i
    by_cases h : i.2 = 0 <;> simp [reversal,mirror,A,rearrange,links,h]
  rw [e]
  exact k

/-- The normalized Wilson law is invariant under time reflection. -/
theorem mirror_law (β : ℝ) :
    MeasurePreserving mirror (law R ν L β) (law R ν L β) := by
  rw [law_eq]
  exact tilt_preserving _ _ (reversal L G) (mirror_prior ν) (weight_mirror R β)

/-- Reflection positivity in the two planes of sites at times 0 and H,
for a continuous observable of the closed half between them. -/
theorem positive {H : ℕ} (hH : 0 < H) (hL : L = 2*H) (β : ℝ) (F : C(Link L → G,ℝ))
    (hF : ∀ x y : Link L → G, (∀ e, upper H e → x e = y e) → F x = F y) :
    0 ≤ ∫ x, F (mirror x) * F x ∂law R ν L β := by
  have _ := hH -- already implied by the size of a nonempty lattice
  let μ := Measure.pi fun _ : Link L => ν
  let D := WilsonResampling.density (energy (L := L) R β)
  let θ := reversal L G
  have : μ.IsMulRightInvariant := haar_right μ
  have hd : ∀ x, 0 < D x := density_pos _
  have u : Uses (front L H ∪ walls L H) F := fun x y h =>
    hF x y fun e he => h (closed_upper e he)
  have v : Uses (front L H)ᶜ (F.comp θ) := fun x y h =>
    u _ _ (mirror_uses hL h)
  have a : (∫ x, F (mirror x) * F x ∂tilt μ D) = mean μ D (F * F.comp θ) := by
    rw [← integral_tilt μ D hd]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      show F (mirror x) * F x = F x * F (mirror x) from mul_comm _ _)
  rw [law_eq,a]
  exact reflected_nonneg μ D hd (front_ratio R hL β) walls_outside (fixed_walls hL)
    mirror_mirror (tilt_invariant μ D θ (mirror_prior ν) (weight_mirror R β)) u v

end

end
end Theory.WilsonMirror
