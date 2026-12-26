import math.WilsonLimits

/-!
# Reflection through the middle of the time links

`WilsonMirror` reflects a periodic lattice in planes of sites. Here time t goes to 1 - t.
When the side is 2H, the two reflection planes cut the time links from time 0 to time 1
and those from time H to time H+1. Every other link lies on one side of the planes.

Split each cut link into a product of two independent Haar variables, one for each side
(`glue`). The Wilson weight then becomes W(x) W(y) K(wing x, wing y), where x and y
describe the two sides and K is the exponential of β times a sum of real traces of
u v⁻¹. For β ≥ 0 that kernel is positive definite. So the law is reflection positive in
these planes for β ≥ 0 (`positive`). Gauge invariance of the observable is not needed.
-/

set_option autoImplicit false

namespace Theory.WilsonMidplane
open Theory.WilsonLocal Theory.WilsonTransfer Theory.WilsonMirror
open Set MeasureTheory WilsonResampling
noncomputable section

/-! ## The reflection -/

section
variable [Extra]
variable {L : ℕ}

theorem apart : (1 : Axis) ≠ 0 := axis10

/-- The site at the opposite time. -/
abbrev back (s : Site L) : Site L := turn 1 s

theorem back_step (s : Site L) : back (s + side L 0) + side L 0 = back s := by
  rw [back,turn_time s apart,← turn_back s apart]

variable {G : Type} [Group G]

/-- Reflection of time t to 1 - t. Time links are inverted. -/
def midway (x : Link L → G) : Link L → G := fun e =>
  if e.2 = 0 then (x (back e.1,0))⁻¹ else x (back e.1 + side L 0,e.2)

theorem midway_time (x : Link L → G) (s : Site L) : midway x (s,0) = (x (back s,0))⁻¹ :=
  ite_eq_left rfl

theorem midway_space (x : Link L → G) (s : Site L) {i : Axis} (h : i ≠ 0) :
    midway x (s,i) = x (back s + side L 0,i) := ite_eq_right h

/-- This is the reflection in a plane of sites followed by one step in time. -/
theorem midway_mirror (x : Link L → G) :
    WilsonVacuum.slide (side L 0) (midway x) = mirror x := by
  funext ⟨s,i⟩
  change midway x (s + side L 0,i) = _
  by_cases h : i = 0
  · subst h
    rw [midway_time,time_link,back,turn_time s apart]
  rw [midway_space x _ h,space_link x s h,back_step,back,turn_space s apart h]

theorem midway_midway (x : Link L → G) : midway (midway x) = x := by
  funext ⟨s,i⟩
  by_cases h : i = 0
  · subst h
    rw [midway_time,midway_time,back,back,turn_turn,inv_inv]
  rw [midway_space _ _ h,midway_space _ _ h,back_step,back,back,turn_turn]

theorem midway_cont [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (midway (G := G) (L := L)) := by
  refine continuous_pi fun e => ?_
  unfold midway
  split_ifs
  · exact (continuous_apply _).inv
  exact continuous_apply _

/-! ## Two sides -/

/-- Links on the side of the times 1, …, H. -/
def Upper (H : ℕ) (e : Link L) : Prop :=
  1 ≤ height e.1 ∧ if e.2 = 0 then height e.1 < H else height e.1 ≤ H

/-- One configuration from two. The first is used at the times 1, …, H, the second at the
other times. A time link which is cut by a plane is a product of both. -/
def glue (H : ℕ) (x y : Link L → G) : Link L → G := fun e =>
  if e.2 = 0 then
    if height e.1 = 0 then y e * x e else if height e.1 < H then x e
      else if height e.1 = H then x e * y e else y e
  else if 1 ≤ height e.1 ∧ height e.1 ≤ H then x e else y e

theorem glue_time (H : ℕ) (x y : Link L → G) (s : Site L) : glue H x y (s,0) =
    if height s = 0 then y (s,0) * x (s,0) else if height s < H then x (s,0)
      else if height s = H then x (s,0) * y (s,0) else y (s,0) := ite_eq_left rfl

theorem glue_space (H : ℕ) (x y : Link L → G) (s : Site L) {i : Axis} (h : i ≠ 0) :
    glue H x y (s,i) = if 1 ≤ height s ∧ height s ≤ H then x (s,i) else y (s,i) := ite_eq_right h

/-- The first configuration is seen on the upper side. -/
theorem glue_upper {H : ℕ} (x y : Link L → G) {e : Link L} (h : Upper H e) :
    glue H x y e = x e := by
  obtain ⟨s,i⟩ := e
  by_cases k : i = 0
  · subst k
    simp only [Upper,ite_true] at h
    rw [glue_time,ite_eq_right (by omega),ite_eq_left h.2]
  simp only [Upper,ite_eq_right k] at h
  rw [glue_space _ _ _ _ k,ite_eq_left h]

variable [NeZero L] {H : ℕ}

theorem height_lt (s : Site L) : height s < L := ZMod.val_lt _

theorem height_back (s : Site L) : height (back s) = if height s = 0 then 0 else L - height s :=
  height_turn s apart

/-- The second configuration is seen on the upper side of the reflected one. -/
theorem glue_midway (hL : L = 2*H) (x y : Link L → G) {e : Link L} (h : Upper H e) :
    midway (glue H x (midway y)) e = y e := by
  obtain ⟨s,i⟩ := e
  have a := height_lt s
  have b := height_back s
  by_cases k : i = 0
  · subst k
    simp only [Upper,ite_true] at h
    rw [ite_eq_right (by omega)] at b
    rw [midway_time,glue_time,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      midway_time,back,back,turn_turn,inv_inv]
  simp only [Upper,ite_eq_right k] at h
  rw [ite_eq_right (by omega)] at b
  have c := height_step hL (back s)
  rw [midway_space _ _ k,glue_space _ _ _ _ k,ite_eq_right (by omega),midway_space _ _ k,back_step,
    back,back,turn_turn]

/-! ## Plaquettes -/

/-- The factor which one side contributes to a plaquette that is cut. -/
def wing (H : ℕ) (x : Link L → G) (p : Site L × Plane) : G :=
  if p.2.val.1 = 0 then
    if height p.1 = 0 then
      x (p.1,0) * x (p.1 + side L 0,p.2.val.2) * (x (p.1 + side L p.2.val.2,0))⁻¹
    else if height p.1 = H then
      (x (p.1 + side L p.2.val.2,0))⁻¹ * (x (p.1,p.2.val.2))⁻¹ * x (p.1,0)
    else 1
  else 1

/-- Plaquettes on the upper side. -/
def Above (H : ℕ) (p : Site L × Plane) : Prop :=
  1 ≤ height p.1 ∧ if p.2.val.1 = 0 then height p.1 < H else height p.1 ≤ H

/-- Plaquettes on the lower side. -/
def Below (H : ℕ) (p : Site L × Plane) : Prop :=
  if p.2.val.1 = 0 then H < height p.1 else height p.1 = 0 ∨ H < height p.1

instance (H : ℕ) (p : Site L × Plane) : Decidable (Above H p) := by
  unfold Above
  infer_instance

instance (H : ℕ) (p : Site L × Plane) : Decidable (Below H p) := by
  unfold Below
  infer_instance

/-- The reflection of the plaquettes. -/
def opposite (L : ℕ) : Site L × Plane ≃ Site L × Plane where
  toFun p := (if p.2.val.1 = 0 then back p.1 else back p.1 + side L 0,p.2)
  invFun p := (if p.2.val.1 = 0 then back p.1 else back p.1 + side L 0,p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    by_cases h : p.2.val.1 = 0
    · simp only [ite_eq_left h,back,turn_turn]
    simp only [ite_eq_right h,back_step]
    exact turn_turn 1 p.1
  right_inv p := by
    refine Prod.ext ?_ rfl
    by_cases h : p.2.val.1 = 0
    · simp only [ite_eq_left h,back,turn_turn]
    simp only [ite_eq_right h,back_step]
    exact turn_turn 1 p.1

theorem below_opposite (hL : L = 2*H) (p : Site L × Plane) :
    Below H (opposite L p) ↔ Above H p := by
  have a := height_lt p.1
  have b := height_back p.1
  have c := height_step hL (back p.1)
  by_cases h : p.2.val.1 = 0
  · simp only [Below,Above,opposite,Equiv.coe_fn_mk,ite_eq_left h]
    split_ifs at b <;> omega
  simp only [Below,Above,opposite,Equiv.coe_fn_mk,ite_eq_right h]
  split_ifs at b <;> omega

end

section
variable [Extra]
variable {L : ℕ} {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

theorem midway_face (x : Link L → G) (p : Site L × Plane) :
    R.trace ((grid (side L)).face p (midway x)) =
      R.trace ((grid (side L)).face (opposite L p) x) := by
  obtain ⟨s,⟨⟨i,j⟩,h⟩⟩ := p
  have hj : j ≠ 0 := second h
  by_cases hi : i = 0
  · subst hi
    change R.trace (midway x (s,0) * (midway x (s + side L 0,j) *
      ((midway x (s + side L j,0))⁻¹ * (midway x (s,j))⁻¹))) =
      R.trace (x (back s,0) * (x (back s + side L 0,j) *
        ((x (back s + side L j,0))⁻¹ * (x (back s,j))⁻¹)))
    rw [midway_time,midway_time,midway_space _ _ hj,midway_space _ _ hj,back_step,
      back,back,turn_side 1 s hj]
    exact trace_rotate R _ _ _ _
  have e : opposite L (s,⟨(i,j),h⟩) = (back s + side L 0,⟨(i,j),h⟩) :=
    Prod.ext (ite_eq_right hi) rfl
  rw [e]
  change R.trace (midway x (s,i) * (midway x (s + side L i,j) *
      ((midway x (s + side L j,i))⁻¹ * (midway x (s,j))⁻¹))) =
    R.trace (x (back s + side L 0,i) * (x (back s + side L 0 + side L i,j) *
      ((x (back s + side L 0 + side L j,i))⁻¹ * (x (back s + side L 0,j))⁻¹)))
  rw [midway_space _ _ hi,midway_space _ _ hi,midway_space _ _ hj,midway_space _ _ hj,
    back,back,back,turn_side 1 s hi,turn_side 1 s hj,add_right_comm _ (side L i),
    add_right_comm _ (side L j)]

omit [Extra] in
theorem low_trace (a b c a' b' c' : G) :
    R.trace ((a'⁻¹ * a) * (b * ((c'⁻¹ * c)⁻¹ * b'⁻¹))) =
      R.trace (a * b * c⁻¹ * (a' * b' * c'⁻¹)⁻¹) := by
  have h := R.cyclic a'⁻¹ (a * b * c⁻¹ * c' * b'⁻¹)
  simp only [mul_inv_rev,inv_inv,mul_assoc] at h ⊢
  exact h

omit [Extra] in
theorem high_trace (a b c a' b' c' : G) :
    R.trace ((a * a'⁻¹) * (b' * ((c * c'⁻¹)⁻¹ * b⁻¹))) =
      R.trace (c⁻¹ * b⁻¹ * a * (c'⁻¹ * b'⁻¹ * a')⁻¹) := by
  have h := R.cyclic (a * a'⁻¹ * b' * c') (c⁻¹ * b⁻¹)
  simp only [mul_inv_rev,inv_inv,mul_assoc] at h ⊢
  exact h

variable [NeZero L] {H : ℕ} [Nonempty N]

/-- The action of one plaquette. It belongs to one side, or it is cut and then it depends
on the two sides only through their factors `wing`. -/
theorem glue_face (hL : L = 2*H) (x y : Link L → G) (p : Site L × Plane) :
    1 - R.trace ((grid (side L)).face p (glue H x (midway y))) =
      (if Above H p then 1 - R.trace ((grid (side L)).face p x) else 0) +
      (if Below H p then 1 - R.trace ((grid (side L)).face p (midway y)) else 0) +
      (1 - R.trace (wing H x p * (wing H y p)⁻¹)) := by
  obtain ⟨s,⟨⟨i,j⟩,h⟩⟩ := p
  have hj : j ≠ 0 := second h
  have lt := height_lt s
  have up := height_step hL s
  have one : R.trace ((1:G) * 1⁻¹) = 1 := by rw [inv_one,mul_one,R.identity]
  by_cases hi : i = 0
  · subst hi
    have sj : height (s + side L j) = height s := height_side s hj
    change 1 - R.trace (glue H x (midway y) (s,0) * (glue H x (midway y) (s + side L 0,j) *
      ((glue H x (midway y) (s + side L j,0))⁻¹ * (glue H x (midway y) (s,j))⁻¹))) =
      (if 1 ≤ height s ∧ height s < H then 1 - R.trace (x (s,0) * (x (s + side L 0,j) *
        ((x (s + side L j,0))⁻¹ * (x (s,j))⁻¹))) else 0) +
      (if H < height s then 1 - R.trace (midway y (s,0) * (midway y (s + side L 0,j) *
        ((midway y (s + side L j,0))⁻¹ * (midway y (s,j))⁻¹))) else 0) + _
    rw [glue_time,glue_time,glue_space _ _ _ _ hj,glue_space _ _ _ _ hj,sj]
    rcases Nat.eq_zero_or_pos (height s) with z|z
    · -- cut between the times 0 and 1
      have f : back s = s := fixed_site hL s (Or.inl z) apart
      have f' : back (s + side L j) = s + side L j :=
        fixed_site hL _ (Or.inl (sj.trans z)) apart
      have w (v : Link L → G) : wing H v (s,⟨(0,j),h⟩) =
          v (s,0) * v (s + side L 0,j) * (v (s + side L j,0))⁻¹ :=
        (ite_eq_left rfl).trans (ite_eq_left z)
      rw [ite_eq_left z,ite_eq_left z,ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),w,w,midway_time,midway_time,midway_space _ _ hj,f,f',zero_add,zero_add,
        low_trace]
    rcases lt_trichotomy (height s) H with q|q|q
    · -- between the planes, on the upper side
      have w (v : Link L → G) : wing H v (s,⟨(0,j),h⟩) = 1 :=
        (ite_eq_left rfl).trans ((ite_eq_right z.ne').trans (ite_eq_right q.ne))
      rw [ite_eq_right z.ne',ite_eq_left q,ite_eq_right z.ne',ite_eq_left q,ite_eq_left (by omega),ite_eq_left (by omega),
        ite_eq_left (by omega),ite_eq_right (by omega),w,w,one,sub_self,add_zero,add_zero]
    · -- cut between the times H and H+1
      have f : back s = s := fixed_site hL s (Or.inr q) apart
      have f' : back (s + side L j) = s + side L j :=
        fixed_site hL _ (Or.inr (sj.trans q)) apart
      have w (v : Link L → G) : wing H v (s,⟨(0,j),h⟩) =
          (v (s + side L j,0))⁻¹ * (v (s,j))⁻¹ * v (s,0) :=
        (ite_eq_left rfl).trans ((ite_eq_right z.ne').trans (ite_eq_left q))
      rw [ite_eq_right z.ne',ite_eq_right (by omega),ite_eq_left q,ite_eq_right z.ne',ite_eq_right (by omega),ite_eq_left q,
        ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),w,w,midway_time,
        midway_time,midway_space _ _ hj,back_step,f,f',zero_add,zero_add,high_trace]
    · -- on the lower side
      have w (v : Link L → G) : wing H v (s,⟨(0,j),h⟩) = 1 :=
        (ite_eq_left rfl).trans ((ite_eq_right z.ne').trans (ite_eq_right q.ne'))
      rw [ite_eq_right z.ne',ite_eq_right (by omega),ite_eq_right q.ne',ite_eq_right z.ne',ite_eq_right (by omega),
        ite_eq_right q.ne',ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left q,w,w,one,
        sub_self,add_zero,zero_add]
  have si : height (s + side L i) = height s := height_side s hi
  have sj : height (s + side L j) = height s := height_side s hj
  have w (v : Link L → G) : wing H v (s,⟨(i,j),h⟩) = 1 := ite_eq_right hi
  have a : Above H (s,⟨(i,j),h⟩) ↔ 1 ≤ height s ∧ height s ≤ H := by
    simp only [Above,ite_eq_right hi]
  have b : Below H (s,⟨(i,j),h⟩) ↔ ¬ (1 ≤ height s ∧ height s ≤ H) := by
    simp only [Below,ite_eq_right hi]
    omega
  rw [w,w,one,sub_self,add_zero]
  change 1 - R.trace (glue H x (midway y) (s,i) * (glue H x (midway y) (s + side L i,j) *
      ((glue H x (midway y) (s + side L j,i))⁻¹ * (glue H x (midway y) (s,j))⁻¹))) = _
  rw [glue_space _ _ _ _ hi,glue_space _ _ _ _ hi,glue_space _ _ _ _ hj,glue_space _ _ _ _ hj,
    si,sj]
  by_cases q : 1 ≤ height s ∧ height s ≤ H
  · rw [ite_eq_left q,ite_eq_left q,ite_eq_left q,ite_eq_left q,ite_eq_left (a.mpr q),ite_eq_right (fun k => b.mp k q),add_zero]
    rfl
  rw [ite_eq_right q,ite_eq_right q,ite_eq_right q,ite_eq_right q,ite_eq_right (fun k => q (a.mp k)),ite_eq_left (b.mpr q),zero_add]
  rfl

/-- The action of one side. -/
def cost (H : ℕ) (β : ℝ) (x : Link L → G) : ℝ :=
  ∑ p, if Above H p then β * (1 - R.trace ((grid (side L)).face p x)) else 0

variable [IsTopologicalGroup G]

/-- The Wilson weight splits into two equal factors and a kernel for the cut plaquettes. -/
theorem glue_weight (hL : L = 2*H) (β : ℝ) (x y : Link L → G) :
    density (energy R β) (glue H x (midway y)) =
      Real.exp (-cost R H β x) * Real.exp (-cost R H β y) *
        R.kernel β (wing H x) (wing H y) := by
  have e (p : Site L × Plane) : energy R β p (glue H x (midway y)) =
      (if Above H p then β * (1 - R.trace ((grid (side L)).face p x)) else 0) +
      (if Below H p then β * (1 - R.trace ((grid (side L)).face (opposite L p) y)) else 0) +
      β * (1 - R.trace (wing H x p * (wing H y p)⁻¹)) := by
    change β * (1 - R.trace _) = _
    rw [glue_face R hL x y p,mul_add,mul_add,mul_ite,mul_ite,mul_zero,midway_face]
  have r : ∑ p, (if Below H p then
      β * (1 - R.trace ((grid (side L)).face (opposite L p) y)) else 0) = cost R H β y := by
    rw [← (opposite L).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    have i : opposite L (opposite L p) = p := (opposite L).left_inv p
    rw [i]
    exact if_congr (below_opposite hL p) rfl rfl
  change Real.exp (-(∑ p, energy R β p (glue H x (midway y)))) = _
  simp only [e,Finset.sum_add_distrib]
  rw [r,Colour.kernel,← Real.exp_add,← Real.exp_add]
  congr 1
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [cost,Colour.interaction,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  ring

end

/-! ## Reflection positivity -/

section
variable [Extra]
variable {L : ℕ} [NeZero L] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- The product Haar measure is invariant under the reflection. -/
theorem midway_prior : MeasurePreserving (midway (G := G) (L := L))
    (Measure.pi fun _ : Link L => ν) (Measure.pi fun _ : Link L => ν) := by
  let E : Link L ≃ Link L := (Equiv.addRight (-side L 0)).prodCongr (Equiv.refl Axis)
  have k := (rearrange_haar ν E).comp (mirror_prior ν)
  have e : midway (G := G) (L := L) = rearrange (G := G) E ∘ ⇑(reversal L G) := by
    funext x e
    change midway x e = mirror x (e.1 + -side L 0,e.2)
    rw [← midway_mirror]
    change _ = midway x (e.1 + -side L 0 + side L 0,e.2)
    rw [neg_add_cancel_right]
  rw [e]
  exact k

omit [CompactSpace G] [T2Space G] in
/-- Two independent Haar configurations are glued into one. -/
theorem glue_prior (H : ℕ) :
    MeasurePreserving (fun p : (Link L → G) × (Link L → G) => glue H p.1 p.2)
      ((Measure.pi fun _ : Link L => ν).prod (Measure.pi fun _ : Link L => ν))
      (Measure.pi fun _ : Link L => ν) := by
  let f (e : Link L) (p : G × G) : G :=
    if e.2 = 0 then
      if height e.1 = 0 then p.2 * p.1 else if height e.1 < H then p.1
        else if height e.1 = H then p.1 * p.2 else p.2
    else if 1 ≤ height e.1 ∧ height e.1 ≤ H then p.1 else p.2
  have m (e : Link L) : MeasurePreserving (f e) (ν.prod ν) ν := by
    simp only [f]
    split_ifs
    · exact measurePreserving_snd.comp (measurePreserving_prod_mul_swap ν ν)
    · exact measurePreserving_fst
    · exact measurePreserving_snd.comp (measurePreserving_prod_mul ν ν)
    · exact measurePreserving_snd
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  exact (measurePreserving_pi (fun _ : Link L => ν.prod ν) (fun _ => ν) m).comp
    ((measurePreserving_arrowProdEquivProdArrow G G (Link L) (fun _ => ν) fun _ => ν).symm
      (MeasurableEquiv.arrowProdEquivProdArrow G G (Link L)))

omit [NeZero L] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem wing_cont (H : ℕ) : Continuous (wing (G := G) (L := L) H) := by
  refine continuous_pi fun p => ?_
  unfold wing
  split_ifs <;> fun_prop

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem cost_cont (H : ℕ) (β : ℝ) : Continuous (cost (L := L) R H β) := by
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs
  · exact (energy R β p).continuous
  exact continuous_const

variable [Nonempty N]

/-- **Reflection positivity through the middle of the time links.** The side is 2H and the
coupling β is not negative. The observable depends on links between the times 1 and H. -/
theorem positive {H : ℕ} (hL : L = 2*H) {β : ℝ} (hb : 0 ≤ β) (F : C(Link L → G,ℝ))
    (hF : ∀ x y : Link L → G, (∀ e, Upper H e → x e = y e) → F x = F y) :
    0 ≤ ∫ x, F (midway x) * F x ∂law R ν L β := by
  let μ := Measure.pi fun _ : Link L => ν
  let D := density (energy (L := L) R β)
  let E : C(Link L → G,ℝ) := F.comp ⟨midway,midway_cont⟩ * F
  have hd : ∀ x, 0 < D x := density_pos _
  have a : ∫ x, F (midway x) * F x ∂tilt μ D = mean μ D E := integral_tilt μ D hd E
  rw [law_eq,a]
  refine div_nonneg ?_ (partition_pos μ D hd).le
  have g : MeasurePreserving (fun p : (Link L → G) × (Link L → G) => glue H p.1 (midway p.2))
      (μ.prod μ) μ := (glue_prior ν H).comp ((MeasurePreserving.id μ).prod (midway_prior ν))
  have i := integral_map (μ := μ.prod μ) g.measurable.aemeasurable
    (f := fun x => (D*E) x) (D*E).continuous.aestronglyMeasurable
  rw [g.map_eq] at i
  rw [i]
  have k := R.reflection μ hb (u := wing H) (wing_cont H)
    (F := fun x => F x * Real.exp (-cost R H β x))
    (F.continuous.mul (cost_cont R H β).neg.rexp)
  refine k.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
  change _ = D (glue H p.1 (midway p.2)) *
    (F (midway (glue H p.1 (midway p.2))) * F (glue H p.1 (midway p.2)))
  rw [hF _ _ fun e he => glue_midway hL p.1 p.2 he,hF _ _ fun e he => glue_upper p.1 _ he]
  change _ = density (energy R β) (glue H p.1 (midway p.2)) * _
  rw [glue_weight R hL]
  ring

end

end
end Theory.WilsonMidplane
