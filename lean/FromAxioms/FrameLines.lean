import FromAxioms.Relativity

/-!
# Changes of frame are straight-line maps

`Relativity.lean` assumes that a change of frame is a straight-line map of place and time,

  `x' = A v * x - v * A v * t`,   `t' = C v * x + D v * t`.

This file derives that form in one dimension of space and one of time. An event is a pair
`![x, t]` of a place and a time. A change of frame with velocity `v` is any map `φ` that turns
the coordinates of an event in one frame into its coordinates in the other. It is not assumed to
be straight. Three conditions are put on it.

* **Homogeneity.** frame symmetry says that the laws are the same at every place and time. So the change of
  frame treats every place and time alike: shifting two events by the same displacement `a` does
  not change the displacement between their images, `φ (p + a) - φ (q + a) = φ p - φ q`.
* **Continuity.** Nearby events have nearby images.
* **The origin moves at `v`.** The origin of the new frame is a body at place `v * t` at time
  `t`. So every event `![v * t, t]` gets the new place `0`.

Homogeneity makes `p ↦ φ p - φ 0` additive: it sends a sum of two events to the sum of their
images. An additive map automatically respects multiplication by fractions, and continuity
extends this to all real numbers, so the map is linear. The origin condition then fixes the top
right entry of its matrix to `-v` times the top left entry. That is the matrix `Frames.mat`.

## Main results

* `linear_of_homogeneous`: a homogeneous continuous map is a linear map plus a constant.
* `first_row`: if the origin moves at `v`, the new place of `![x, t]` is `A * (x - v * t)`.
* `eq_matOf`, `frames_of_homogeneous`: a family of homogeneous continuous changes of frame
  whose origins move at their velocities is a `Frames` family. Each change of frame is its
  matrix `Frames.mat`, after a shift that only resets the new clock.
* `relativity_of_maps`: the relativity principle, stated for the maps themselves, gives
  `Frames.Relativity`.
* `galileo_or_einstein_of_maps`: Step 6 with no straight-line assumption. Every change of frame
  is Galileo's `![x - v t, t]`, or every one is Einstein's `![γ (x - v t), γ (t - v x / c ^ 2)]`.
* `mapRelativity_mapsOf`, `lorentz_maps_meet_hypotheses`, `galilean_maps_meet_hypotheses`:
  the converse. Every family that obeys `Frames.Relativity` meets the hypotheses for maps, so
  they are not empty: Galileo's rule and Einstein's rule both meet them.
* `homogeneous_of_uniform_motion`: a second route to homogeneity. A one-to-one continuous map
  that sends the worldline of every uniform motion onto a straight line is homogeneous.
  `uniform_motion_mapsOf` shows that these hypotheses are met by Galileo's and Einstein's rules.

## What stays assumed

Continuity is a named hypothesis of `IsFrameChange`. Everything is in one dimension of space.
That a change of frame keeps the direction of the `x` axis (`0 < A v`) is still a hypothesis,
as in `Relativity.lean`. In the second route, that a worldline goes onto a whole line, and that
this holds for motions at every speed, are part of the hypothesis `KeepsUniformMotion`.
-/

namespace FromAxioms.FrameLines

open Matrix Filter Topology FromAxioms.Relativity

noncomputable section

/-- An event: a place `x` and a time `t`, written `![x, t]`. -/
abbrev Event := Fin 2 → ℝ

/-! ## Homogeneity and continuity give a straight-line map -/

/-- **Homogeneity of space and time.** By frame symmetry every place and every time are alike. So a change
of frame `φ` cannot care where two events are, only how far apart they are: shifting both by the
same displacement `a` does not change the displacement between their images. -/
def Homogeneous (φ : Event → Event) : Prop :=
  ∀ p q a : Event, φ (p + a) - φ (q + a) = φ p - φ q

/-- Measured from the image of the origin event, a homogeneous map adds:
`φ (p + q) - φ 0 = (φ p - φ 0) + (φ q - φ 0)`. -/
theorem homogeneous_add {φ : Event → Event} (h : Homogeneous φ) (p q : Event) :
    φ (p + q) - φ 0 = (φ p - φ 0) + (φ q - φ 0) := by
  have e := h p 0 q
  rw [zero_add] at e
  rw [← e]
  abel

/-- The map `p ↦ φ p - φ 0` of a homogeneous `φ`, as a map that adds. -/
def addPart (φ : Event → Event) (h : Homogeneous φ) : Event →+ Event where
  toFun p := φ p - φ 0
  map_zero' := sub_self _
  map_add' := homogeneous_add h

/-- A homogeneous continuous map scales: `φ (r • p) - φ 0 = r • (φ p - φ 0)` for every real
`r`. Adding gives this for whole numbers and then for fractions. Continuity extends it from the
fractions to all real numbers. -/
theorem addPart_smul {φ : Event → Event} (h : Homogeneous φ) (hc : Continuous φ) (r : ℝ)
    (p : Event) : φ (r • p) - φ 0 = r • (φ p - φ 0) :=
  map_real_smul (addPart φ h) (hc.sub continuous_const) r p

/-- **Homogeneity and continuity give a straight-line map.** A homogeneous continuous map is a
real linear map `L` plus the constant `φ 0`. -/
theorem linear_of_homogeneous {φ : Event → Event} (h : Homogeneous φ) (hc : Continuous φ) :
    ∃ L : Event →L[ℝ] Event, ∀ p, φ p = φ 0 + L p :=
  ⟨(addPart φ h).toRealLinearMap (hc.sub continuous_const), fun p => by simp [addPart]⟩

/-- Every event is `x` times the unit of place plus `t` times the unit of time. -/
theorem event_eq (p : Event) : p = p 0 • ![1, 0] + p 1 • ![0, 1] := by
  ext i
  fin_cases i <;> simp

/-- A homogeneous continuous map is fixed by the images of three events: the origin event, the
unit of place `![1, 0]` and the unit of time `![0, 1]`. -/
theorem eq_coeffs {φ : Event → Event} (h : Homogeneous φ) (hc : Continuous φ) (p : Event) :
    φ p = φ 0 + p 0 • (φ ![1, 0] - φ 0) + p 1 • (φ ![0, 1] - φ 0) := by
  have e := homogeneous_add h (p 0 • ![1, 0]) (p 1 • ![0, 1])
  rw [← event_eq p, addPart_smul h hc, addPart_smul h hc] at e
  rw [add_assoc, ← e]
  abel

/-! ## The origin of the new frame moves at velocity `v` -/

/-- **The origin of the new frame moves at velocity `v`.** The body that the new frame calls its
origin is at place `v * t` at time `t`. Every event on its worldline gets the new place `0`. -/
def OriginMoves (φ : Event → Event) (v : ℝ) : Prop :=
  ∀ t : ℝ, φ ![v * t, t] 0 = 0

/-- The event where the two origins meet keeps the place `0`. -/
theorem origin_zero {φ : Event → Event} {v : ℝ} (ho : OriginMoves φ v) : φ 0 0 = 0 := by
  have e : (![v * 0, 0] : Event) = 0 := by
    ext i
    fin_cases i <;> simp
  have h0 := ho 0
  rwa [e] at h0

/-- The three conditions on a change of frame with velocity `v`. -/
structure IsFrameChange (φ : Event → Event) (v : ℝ) : Prop where
  /-- every place and every time are alike -/
  homogeneous : Homogeneous φ
  /-- nearby events have nearby images -/
  continuous : Continuous φ
  /-- the origin of the new frame moves at velocity `v` -/
  origin : OriginMoves φ v

/-- The matrix of a change of frame `φ` with velocity `v`, in the shape of `Frames.mat`. The
entries are read off from the images of the unit of place and the unit of time. -/
def matOf (φ : Event → Event) (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![φ ![1, 0] 0 - φ 0 0, -v * (φ ![1, 0] 0 - φ 0 0);
     φ ![1, 0] 1 - φ 0 1, φ ![0, 1] 1 - φ 0 1]

/-- **A change of frame is its matrix.** Let `φ` be a homogeneous continuous change of frame
whose origin moves at velocity `v`. Then `φ p = φ 0 + matOf φ v *ᵥ p`. By `origin_zero` the
constant `φ 0` has place `0`, so it only resets the new clock. -/
theorem eq_matOf {φ : Event → Event} {v : ℝ} (hf : IsFrameChange φ v) (p : Event) :
    φ p = φ 0 + matOf φ v *ᵥ p := by
  have e := eq_coeffs hf.homogeneous hf.continuous p
  have h0 := origin_zero hf.origin
  -- the worldline of the new origin fixes the top right entry
  have e1 := congrFun (eq_coeffs hf.homogeneous hf.continuous ![v * 1, 1]) 0
  rw [hf.origin 1] at e1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, h0] at e1
  have top : φ ![0, 1] 0 - φ 0 0 = -v * (φ ![1, 0] 0 - φ 0 0) := by
    rw [h0]
    linear_combination -e1
  have e0 := congrFun e 0
  have e1' := congrFun e 1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1'
  ext i
  fin_cases i
  · simp only [Pi.add_apply, Matrix.mulVec_fin_two, matOf]
    simp
    linear_combination e0 + p 1 * top
  · simp only [Pi.add_apply, Matrix.mulVec_fin_two, matOf]
    simp
    linear_combination e1'

/-- **The first row.** If the origin of the new frame moves at velocity `v`, the new place of
the event `![x, t]` is `A * (x - v * t)`, with the stretch factor `A = φ ![1, 0] 0 - φ 0 0`. -/
theorem first_row {φ : Event → Event} {v : ℝ} (hf : IsFrameChange φ v) (x t : ℝ) :
    φ ![x, t] 0 = (φ ![1, 0] 0 - φ 0 0) * (x - v * t) := by
  have e := congrFun (eq_matOf hf ![x, t]) 0
  simp [matOf, origin_zero hf.origin] at e
  rw [e, origin_zero hf.origin]
  ring

/-! ## A family of changes of frame is a `Frames` family -/

/-- The coefficients of a family of changes of frame `φ v`, one for each velocity `v` in `Vel`,
in the form used by `Relativity.lean`. They are read off from the images of the unit of place
`![1, 0]` and the unit of time `![0, 1]`. -/
def framesOf (Vel : Set ℝ) (φ : ℝ → Event → Event) : Frames where
  Vel := Vel
  A v := φ v ![1, 0] 0 - φ v 0 0
  C v := φ v ![1, 0] 1 - φ v 0 1
  D v := φ v ![0, 1] 1 - φ v 0 1

/-- The matrix of the family at velocity `v` is the matrix of its member `φ v`. -/
theorem framesOf_mat (Vel : Set ℝ) (φ : ℝ → Event → Event) (v : ℝ) :
    (framesOf Vel φ).mat v = matOf (φ v) v := rfl

/-- **Straightness from frame symmetry.** Take a family of changes of frame `φ v`, one for
each velocity `v` in `Vel`. Let each be homogeneous and continuous, with the origin of the new
frame moving at `v`. Then the family is a `Frames` family in the sense of `Relativity.lean`:
each `φ v` is the matrix `F.mat v`, after a shift `φ v 0` that only resets the new clock. -/
theorem frames_of_homogeneous (Vel : Set ℝ) (φ : ℝ → Event → Event)
    (hφ : ∀ v ∈ Vel, IsFrameChange (φ v) v) :
    ∃ F : Frames, F.Vel = Vel ∧ ∀ v ∈ Vel, ∀ p, φ v p = φ v 0 + F.mat v *ᵥ p :=
  ⟨framesOf Vel φ, rfl, fun v hv p => by rw [framesOf_mat]; exact eq_matOf (hφ v hv) p⟩

/-- The same with the usual setting of clocks: both observers call the event where their
origins meet `![0, 0]`. Then each change of frame is exactly its matrix. -/
theorem frames_of_homogeneous_clock (Vel : Set ℝ) (φ : ℝ → Event → Event)
    (hφ : ∀ v ∈ Vel, IsFrameChange (φ v) v) (clock : ∀ v ∈ Vel, φ v 0 = 0) :
    ∃ F : Frames, F.Vel = Vel ∧ ∀ v ∈ Vel, ∀ p, φ v p = F.mat v *ᵥ p :=
  ⟨framesOf Vel φ, rfl, fun v hv p => by
    rw [framesOf_mat, eq_matOf (hφ v hv) p, clock v hv, zero_add]⟩

/-! ## The relativity principle for the maps themselves -/

/-- The mirror that turns the `x` axis around: `![x, t] ↦ ![-x, t]`. -/
def mirror (p : Event) : Event := ![-p 0, p 1]

/-- The mirror is the matrix `!![-1, 0; 0, 1]`. -/
theorem mirror_eq (p : Event) : mirror p = !![-1, 0; 0, 1] *ᵥ p := by
  ext i
  fin_cases i <;> simp [mirror, Matrix.vecHead, Matrix.vecTail]

/-- **The relativity principle, stated for the changes of frame themselves.** These are the
conditions of `Frames.Relativity` with each matrix replaced by the map it stands for. Each
equality between maps only needs to hold up to a constant shift `c`, the same for every event.
Such a shift only moves the zero of the new clock and of the new ruler, so it says nothing about
how the frames move. -/
structure MapRelativity (Vel : Set ℝ) (φ : ℝ → Event → Event) : Prop where
  /-- if a frame can move at `v`, a frame can move at `-v` -/
  neg_mem : ∀ v ∈ Vel, -v ∈ Vel
  /-- some frame moves -/
  exists_ne : ∃ v ∈ Vel, v ≠ 0
  /-- isotropy: seen in a mirror that turns the `x` axis around, the change of frame with
  velocity `v` is the change of frame with velocity `-v`, up to a shift -/
  isotropy : ∀ v ∈ Vel, ∃ c : Event, ∀ p, φ (-v) (mirror p) = c + mirror (φ v p)
  /-- reciprocity: the change of frame with velocity `v` undoes the one with velocity `-v`,
  up to a shift -/
  inverse : ∀ v ∈ Vel, ∃ c : Event, ∀ p, φ v (φ (-v) p) = c + p
  /-- two changes of frame in a row are again a change of frame, up to a shift -/
  compose : ∀ u ∈ Vel, ∀ v ∈ Vel, ∃ w ∈ Vel, ∃ c : Event, ∀ p, φ u (φ v p) = c + φ w p

/-- Two maps `p ↦ c + M *ᵥ p` that agree at every event have the same matrix. -/
theorem mat_eq_of_forall {c c' : Event} {M M' : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ p, c + M *ᵥ p = c' + M' *ᵥ p) : M = M' := by
  have h0 := h 0
  simp only [Matrix.mulVec_zero, add_zero] at h0
  apply Matrix.mulVec_injective
  funext p
  have hp := h p
  rw [h0] at hp
  exact add_left_cancel hp

/-- Doing `g` and then `f`, each a matrix plus a constant, is the product matrix plus a
constant. -/
theorem comp_affine {f g : Event → Event} {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (hf : ∀ p, f p = f 0 + M *ᵥ p) (hg : ∀ p, g p = g 0 + N *ᵥ p) (p : Event) :
    f (g p) = (f 0 + M *ᵥ g 0) + (M * N) *ᵥ p := by
  rw [hf (g p), hg p, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- **The relativity principle for the maps gives `Frames.Relativity`.** So every result of
`Relativity.lean` applies to a family of homogeneous continuous changes of frame. -/
theorem relativity_of_maps (Vel : Set ℝ) (φ : ℝ → Event → Event)
    (hφ : ∀ v ∈ Vel, IsFrameChange (φ v) v) (h : MapRelativity Vel φ) :
    (framesOf Vel φ).Relativity := by
  have rep : ∀ v ∈ Vel, ∀ p, φ v p = φ v 0 + (framesOf Vel φ).mat v *ᵥ p :=
    fun v hv p => by rw [framesOf_mat]; exact eq_matOf (hφ v hv) p
  -- the mirror, written with matrices
  have hmir : ∀ v ∈ Vel, (framesOf Vel φ).mat (-v) * !![-1, 0; 0, 1] =
      !![-1, 0; 0, 1] * (framesOf Vel φ).mat v := by
    intro v hv
    obtain ⟨c, hc⟩ := h.isotropy v hv
    apply mat_eq_of_forall (c := φ (-v) 0) (c' := c + !![-1, 0; 0, 1] *ᵥ φ v 0)
    intro p
    have e1 : φ (-v) (mirror p) =
        φ (-v) 0 + ((framesOf Vel φ).mat (-v) * !![-1, 0; 0, 1]) *ᵥ p := by
      rw [rep (-v) (h.neg_mem v hv) (mirror p), mirror_eq p, Matrix.mulVec_mulVec]
    have e2 : c + mirror (φ v p) =
        (c + !![-1, 0; 0, 1] *ᵥ φ v 0) + (!![-1, 0; 0, 1] * (framesOf Vel φ).mat v) *ᵥ p := by
      rw [mirror_eq (φ v p), rep v hv p, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
    exact e1.symm.trans ((hc p).trans e2)
  have entries : ∀ v ∈ Vel, (framesOf Vel φ).A (-v) = (framesOf Vel φ).A v ∧
      (framesOf Vel φ).C (-v) = -(framesOf Vel φ).C v ∧
      (framesOf Vel φ).D (-v) = (framesOf Vel φ).D v := by
    intro v hv
    have hm := hmir v hv
    rw [Frames.mat, Frames.mat, Matrix.mul_fin_two, Matrix.mul_fin_two] at hm
    have h00 := congrFun (congrFun hm 0) 0
    have h10 := congrFun (congrFun hm 1) 0
    have h11 := congrFun (congrFun hm 1) 1
    simp at h00 h10 h11
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨h.neg_mem, h.exists_ne, fun v hv => (entries v hv).1, fun v hv => (entries v hv).2.1,
    fun v hv => (entries v hv).2.2, ?_, ?_⟩
  · intro v hv
    have hnv := h.neg_mem v hv
    obtain ⟨c, hc⟩ := h.inverse v hv
    apply mat_eq_of_forall (c := φ v 0 + (framesOf Vel φ).mat v *ᵥ φ (-v) 0) (c' := c)
    intro p
    rw [← comp_affine (rep v hv) (rep (-v) hnv) p, hc p, Matrix.one_mulVec]
  · intro u hu v hv
    obtain ⟨w, hw, c, hcomp⟩ := h.compose u hu v hv
    refine ⟨w, hw, mat_eq_of_forall (c := φ u 0 + (framesOf Vel φ).mat u *ᵥ φ v 0)
      (c' := c + φ w 0) fun p => ?_⟩
    rw [← comp_affine (rep u hu) (rep v hv) p, hcomp p, rep w hw p, add_assoc]

/-- **Step 6 with no straight-line assumption: Galileo or Einstein.** Take a family of
homogeneous continuous changes of frame whose origins move at their velocities, that obeys the
relativity principle and never turns the `x` axis around. Let both observers call the event where
their origins meet `![0, 0]`. Then either every change of frame is Galileo's,
`![x, t] ↦ ![x - v t, t]`, or there is a top speed `c` and every change of frame is Einstein's,
`![x, t] ↦ ![γ (x - v t), γ (t - v x / c ^ 2)]` with `γ = gam c v`. -/
theorem galileo_or_einstein_of_maps (Vel : Set ℝ) (φ : ℝ → Event → Event)
    (hφ : ∀ v ∈ Vel, IsFrameChange (φ v) v) (h : MapRelativity Vel φ)
    (clock : ∀ v ∈ Vel, φ v 0 = 0) (axis : ∀ v ∈ Vel, 0 < φ v ![1, 0] 0) :
    (∀ v ∈ Vel, ∀ x t : ℝ, φ v ![x, t] = ![x - v * t, t]) ∨
      ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Vel, |v| < c ∧ ∀ x t : ℝ,
        φ v ![x, t] = ![gam c v * (x - v * t), gam c v * (t - v * x / c ^ 2)] := by
  have rep : ∀ v ∈ Vel, ∀ p, φ v p = (framesOf Vel φ).mat v *ᵥ p := fun v hv p => by
    rw [framesOf_mat, eq_matOf (hφ v hv) p, clock v hv, zero_add]
  have hpos : ∀ v ∈ (framesOf Vel φ).Vel, 0 < (framesOf Vel φ).A v := fun v hv => by
    show 0 < φ v ![1, 0] 0 - φ v 0 0
    rw [clock v hv]
    simpa using axis v hv
  rcases galileo_or_einstein (framesOf Vel φ) (relativity_of_maps Vel φ hφ h) hpos with
    gal | ⟨c, hc, lor⟩
  · left
    intro v hv x t
    obtain ⟨hA, hC, hD⟩ := gal v hv
    rw [rep v hv, Frames.mat, hA, hC, hD]
    ext i
    fin_cases i
    · simp
      ring
    · simp
  · right
    refine ⟨c, hc, fun v hv => ⟨(lor v hv).1, fun x t => ?_⟩⟩
    obtain ⟨-, hA, hC, hD⟩ := lor v hv
    have hA' : (framesOf Vel φ).A v = gam c v := hA
    rw [rep v hv, Frames.mat, hC, hD, hA']
    ext i
    fin_cases i <;> simp <;> ring

/-! ## The hypotheses can be met

Every `Frames` family that obeys `Frames.Relativity`, written as maps, meets the hypotheses
above. So the map form asks no more than the matrix form, and both Galileo's rule and Einstein's
rule meet it. -/

/-- The maps of a `Frames` family: the change of frame with velocity `v` sends the event `p` to
`F.mat v *ᵥ p`. -/
def mapsOf (F : Frames) (v : ℝ) (p : Event) : Event := F.mat v *ᵥ p

/-- Each map of a `Frames` family is homogeneous and continuous, and the origin of the new frame
moves at velocity `v`. -/
theorem isFrameChange_mapsOf (F : Frames) (v : ℝ) : IsFrameChange (mapsOf F v) v where
  homogeneous p q a := by
    simp only [mapsOf, Matrix.mulVec_add]
    abel
  continuous := by
    unfold mapsOf
    fun_prop
  origin t := by
    simp [mapsOf, Frames.mat]
    ring

/-- A `Frames` family that obeys `Frames.Relativity` obeys the relativity principle for maps. -/
theorem mapRelativity_mapsOf (F : Frames) (h : F.Relativity) :
    MapRelativity F.Vel (mapsOf F) where
  neg_mem := h.neg_mem
  exists_ne := h.exists_ne
  isotropy v hv := ⟨0, fun p => by
    simp only [zero_add, mapsOf, Frames.mat, h.A_neg v hv, h.C_neg v hv, h.D_neg v hv, mirror,
      Matrix.mulVec_fin_two]
    ext i
    fin_cases i <;> simp
    ring⟩
  inverse v hv := ⟨0, fun p => by
    simp only [zero_add, mapsOf, Matrix.mulVec_mulVec, h.inv v hv, Matrix.one_mulVec]⟩
  compose u hu v hv := by
    obtain ⟨w, hw, hm⟩ := h.comp u hu v hv
    exact ⟨w, hw, 0, fun p => by simp only [zero_add, mapsOf, Matrix.mulVec_mulVec, hm]⟩

/-- **Einstein's rule meets every hypothesis of `galileo_or_einstein_of_maps`.** Written as
maps, the rule with top speed `c` is homogeneous and continuous, its origins move at their
velocities, it obeys the relativity principle for maps, it sends the meeting event to `![0, 0]`,
and it keeps the direction of the `x` axis. -/
theorem lorentz_maps_meet_hypotheses (c : ℝ) (hc : 0 < c) :
    (∀ v ∈ (lorentz c).Vel, IsFrameChange (mapsOf (lorentz c) v) v) ∧
      MapRelativity (lorentz c).Vel (mapsOf (lorentz c)) ∧
      (∀ v ∈ (lorentz c).Vel, mapsOf (lorentz c) v 0 = 0) ∧
      ∀ v ∈ (lorentz c).Vel, 0 < mapsOf (lorentz c) v ![1, 0] 0 := by
  refine ⟨fun v _ => isFrameChange_mapsOf _ v,
    mapRelativity_mapsOf _ (lorentz_relativity c hc),
    fun v _ => Matrix.mulVec_zero _, fun v hv => ?_⟩
  have hA := lorentz_pos c hc v hv
  simpa [mapsOf, Frames.mat] using hA

/-- **Galileo's rule meets every hypothesis of `galileo_or_einstein_of_maps`.** -/
theorem galilean_maps_meet_hypotheses :
    (∀ v ∈ galilean.Vel, IsFrameChange (mapsOf galilean v) v) ∧
      MapRelativity galilean.Vel (mapsOf galilean) ∧
      (∀ v ∈ galilean.Vel, mapsOf galilean v 0 = 0) ∧
      ∀ v ∈ galilean.Vel, 0 < mapsOf galilean v ![1, 0] 0 := by
  refine ⟨fun v _ => isFrameChange_mapsOf _ v, mapRelativity_mapsOf _ galilean_relativity,
    fun v _ => Matrix.mulVec_zero _, fun v hv => ?_⟩
  have hA := galilean_pos v hv
  simpa [mapsOf, Frames.mat] using hA

/-! ## A second route: uniform motion looks uniform

A body that moves uniformly in one frame moves uniformly in the other. Its worldline is a
straight line `x = x₀ + u t`, and its image is again a straight line. This section shows that a
one-to-one continuous map with this property is homogeneous, so the results above apply. The
proof is the parallelogram argument: the four sides of a parallelogram of worldlines go to two
pairs of lines that do not meet, so the image is again a parallelogram. -/

/-- The signed area `p 0 * q 1 - p 1 * q 0` of the parallelogram on two events. It is zero
exactly when `p` and `q` point along the same line. -/
def area (p q : Event) : ℝ := p 0 * q 1 - p 1 * q 0

/-- The straight line through the event `q` along the direction `e`: the events `x` for which
`x - q` points along `e`. -/
def line (q e : Event) : Set Event := {x | area e (x - q) = 0}

/-- **Uniform motion looks uniform.** `φ` sends the worldline of every uniform motion onto a
whole straight line. A uniform motion has a worldline `line p d` whose direction `d` has a
nonzero time part `d 1`. Two parts of this are assumed here, not derived. First, the image is
the whole line, not only part of it. Second, the condition covers motions at every speed, also
those faster than a top speed `c`, which no body can have; their images may be lines of constant
time, which are not worldlines. So it does not follow from asking only that the worldlines of
bodies go to worldlines of bodies, for `φ` and for its inverse. Invertible straight-line maps,
among them Galileo's and Einstein's, meet the condition (`keepsUniformMotion_mulVec`). -/
def KeepsUniformMotion (φ : Event → Event) : Prop :=
  ∀ p d : Event, d 1 ≠ 0 → ∃ q e : Event, e ≠ 0 ∧ φ '' line p d = line q e

/-- Swapping the two events changes the sign of the area. -/
theorem area_antisymm (p q : Event) : area p q = -area q p := by
  unfold area
  ring

/-- A line passes through its own base event. -/
theorem mem_line_self (q e : Event) : q ∈ line q e := by
  simp [line, area]

/-- One step along its direction stays on the line. -/
theorem mem_line_add (q e : Event) : q + e ∈ line q e := by
  simp only [line, Set.mem_ofPred_eq, add_sub_cancel_left, area]
  ring

/-- Two events on one line differ by a multiple of its direction. -/
theorem area_of_mem {q e a b : Event} (ha : a ∈ line q e) (hb : b ∈ line q e) :
    area e (a - b) = 0 := by
  simp only [line, Set.mem_ofPred_eq, area, Pi.sub_apply] at ha hb ⊢
  linear_combination ha - hb

/-- In the plane, two directions that both point along a nonzero `e` point along each other. -/
theorem area_pivot {e u w : Event} (he : e ≠ 0) (hu : area e u = 0) (hw : area e w = 0) :
    area u w = 0 := by
  unfold area at *
  have h0 : e 0 * (u 0 * w 1 - u 1 * w 0) = 0 := by linear_combination u 0 * hw - w 0 * hu
  have h1 : e 1 * (u 0 * w 1 - u 1 * w 0) = 0 := by linear_combination u 1 * hw - w 1 * hu
  by_contra hne
  apply he
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right hne
  · exact (mul_eq_zero.mp h1).resolve_right hne

/-- Two lines in the plane whose directions are not parallel meet. -/
theorem lines_meet {q₁ e₁ q₂ e₂ : Event} (h : area e₁ e₂ ≠ 0) :
    ∃ x, x ∈ line q₁ e₁ ∧ x ∈ line q₂ e₂ := by
  refine ⟨q₁ + (area e₂ (q₁ - q₂) / area e₁ e₂) • e₁, ?_, ?_⟩
  · simp only [line, Set.mem_ofPred_eq, area, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · have key : area e₂ (q₁ - q₂) / area e₁ e₂ * area e₁ e₂ = area e₂ (q₁ - q₂) :=
      div_mul_cancel₀ _ h
    simp only [line, Set.mem_ofPred_eq, area, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at key ⊢
    linear_combination -key

/-- **Parallel worldlines go to parallel lines.** Take two different parallel worldlines, through
`p` and `p'` along `d`. A one-to-one map that keeps uniform motion sends them to two lines that
do not meet, and in the plane such lines are parallel. -/
theorem parallel_images {φ : Event → Event} (hi : Function.Injective φ)
    (hs : KeepsUniformMotion φ) {p p' d : Event} (hd : d 1 ≠ 0) (hp : area d (p' - p) ≠ 0)
    {x₁ x₂ y₁ y₂ : Event} (hx₁ : x₁ ∈ line p d) (hx₂ : x₂ ∈ line p d) (hy₁ : y₁ ∈ line p' d)
    (hy₂ : y₂ ∈ line p' d) : area (φ x₂ - φ x₁) (φ y₂ - φ y₁) = 0 := by
  obtain ⟨q₁, e₁, he₁, h₁⟩ := hs p d hd
  obtain ⟨q₂, e₂, he₂, h₂⟩ := hs p' d hd
  -- the two image lines do not meet, so they are parallel
  have hpar : area e₁ e₂ = 0 := by
    by_contra hne
    obtain ⟨z, hz₁, hz₂⟩ := lines_meet (q₁ := q₁) (q₂ := q₂) hne
    rw [← h₁] at hz₁
    rw [← h₂] at hz₂
    obtain ⟨x, hx, rfl⟩ := hz₁
    obtain ⟨y, hy, hyx⟩ := hz₂
    obtain rfl := hi hyx
    apply hp
    simp only [line, Set.mem_ofPred_eq, area, Pi.sub_apply] at hx hy ⊢
    linear_combination hx - hy
  have m₁ : ∀ x ∈ line p d, φ x ∈ line q₁ e₁ := fun x hx => h₁ ▸ Set.mem_image_of_mem φ hx
  have m₂ : ∀ y ∈ line p' d, φ y ∈ line q₂ e₂ := fun y hy => h₂ ▸ Set.mem_image_of_mem φ hy
  have a₁ : area e₁ (φ x₂ - φ x₁) = 0 := area_of_mem (m₁ x₂ hx₂) (m₁ x₁ hx₁)
  have a₂ : area e₂ (φ y₂ - φ y₁) = 0 := area_of_mem (m₂ y₂ hy₂) (m₂ y₁ hy₁)
  have a₃ : area e₂ e₁ = 0 := by rw [area_antisymm, hpar, neg_zero]
  exact area_pivot he₁ a₁ (area_pivot he₂ a₃ a₂)

/-- **A corner stays a corner.** If `a` points along a worldline and `b` does not point along
`a`, then `φ a - φ 0` and `φ b - φ 0` do not point along one line. -/
theorem independent_images {φ : Event → Event} (hi : Function.Injective φ)
    (hs : KeepsUniformMotion φ) {a b : Event} (ha : a 1 ≠ 0) (hab : area a b ≠ 0) :
    area (φ a - φ 0) (φ b - φ 0) ≠ 0 := by
  obtain ⟨q, e, -, h⟩ := hs 0 a ha
  have m : ∀ x ∈ line 0 a, φ x ∈ line q e := fun x hx => h ▸ Set.mem_image_of_mem φ hx
  have h0 : (0 : Event) ∈ line 0 a := mem_line_self 0 a
  have ha' : a ∈ line 0 a := by simpa using mem_line_add 0 a
  have hu : φ a - φ 0 ≠ 0 := by
    intro h'
    have : a = 0 := hi (sub_eq_zero.mp h')
    exact ha (by rw [this]; rfl)
  intro hdet
  have e₁ : area e (φ a - φ 0) = 0 := area_of_mem (m a ha') (m 0 h0)
  have e₂ : area e (φ b - φ 0) = 0 :=
    area_pivot hu (by rw [area_antisymm, e₁, neg_zero]) hdet
  have hb : φ b ∈ φ '' line 0 a := by
    rw [h]
    have k := m 0 h0
    simp only [line, Set.mem_ofPred_eq, area, Pi.sub_apply] at k e₂ ⊢
    linear_combination e₂ + k
  obtain ⟨x, hx, hxb⟩ := hb
  obtain rfl := hi hxb
  apply hab
  simpa [line, area] using hx

/-- **The parallelogram rule.** If `a` and `b` point along worldlines and not along each other,
then `φ (a + b) - φ 0 = (φ a - φ 0) + (φ b - φ 0)`. -/
theorem add_of_worldlines {φ : Event → Event} (hi : Function.Injective φ)
    (hs : KeepsUniformMotion φ) {a b : Event} (ha : a 1 ≠ 0) (hb : b 1 ≠ 0)
    (hab : area a b ≠ 0) : φ (a + b) - φ 0 = (φ a - φ 0) + (φ b - φ 0) := by
  have hba : area b (a - 0) ≠ 0 := by
    rw [sub_zero, area_antisymm]
    exact neg_ne_zero.mpr hab
  have hab' : area a (b - 0) ≠ 0 := by rwa [sub_zero]
  -- the sides along `a`
  have s₁ := parallel_images hi hs ha hab' (mem_line_self 0 a) (by simpa using mem_line_add 0 a)
    (mem_line_self b a) (by simpa [add_comm] using mem_line_add b a)
  -- the sides along `b`
  have s₂ := parallel_images hi hs hb hba (mem_line_self 0 b) (by simpa using mem_line_add 0 b)
    (mem_line_self a b) (mem_line_add a b)
  have s₃ := independent_images hi hs ha hab
  unfold area at s₁ s₂ s₃
  simp only [Pi.sub_apply] at s₁ s₂ s₃
  have k₀ : (φ (a + b) 0 - φ a 0 - φ b 0 + φ 0 0) *
      ((φ a 0 - φ 0 0) * (φ b 1 - φ 0 1) - (φ a 1 - φ 0 1) * (φ b 0 - φ 0 0)) = 0 := by
    linear_combination (φ b 0 - φ 0 0) * s₁ - (φ a 0 - φ 0 0) * s₂
  have k₁ : (φ (a + b) 1 - φ a 1 - φ b 1 + φ 0 1) *
      ((φ a 0 - φ 0 0) * (φ b 1 - φ 0 1) - (φ a 1 - φ 0 1) * (φ b 0 - φ 0 0)) = 0 := by
    linear_combination (φ b 1 - φ 0 1) * s₁ - (φ a 1 - φ 0 1) * s₂
  have z₀ := (mul_eq_zero.mp k₀).resolve_right s₃
  have z₁ := (mul_eq_zero.mp k₁).resolve_right s₃
  ext i
  fin_cases i
  · show φ (a + b) 0 - φ 0 0 = φ a 0 - φ 0 0 + (φ b 0 - φ 0 0)
    linear_combination z₀
  · show φ (a + b) 1 - φ 0 1 = φ a 1 - φ 0 1 + (φ b 1 - φ 0 1)
    linear_combination z₁

/-- An affine expression `a + t * b` with `b ≠ 0` is nonzero for all small positive `t`. -/
theorem eventually_ne_zero (a b : ℝ) (hb : b ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * b ≠ 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add]
    exact mul_ne_zero (Set.mem_Ioi.mp ht).ne' hb
  · have hc : ContinuousAt (fun t : ℝ => a + t * b) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using ha)).filter_mono nhdsWithin_le_nhds

/-- Two continuous curves that agree for all small positive times agree at time `0`. -/
theorem eq_of_eventually {f g : ℝ → Event} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = g t) : f 0 = g 0 :=
  tendsto_nhds_unique ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    (((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ ht => ht.symm))

/-- A one-to-one continuous map that keeps uniform motion adds, measured from the image of the
origin event. The parallelogram rule covers two worldline directions that are not parallel.
Continuity covers the remaining pairs, which are limits of such pairs. -/
theorem additive_of_uniform_motion {φ : Event → Event} (hi : Function.Injective φ)
    (hc : Continuous φ) (hs : KeepsUniformMotion φ) (p q : Event) :
    φ (p + q) - φ 0 = (φ p - φ 0) + (φ q - φ 0) := by
  -- first when `p` points along a worldline: move `q` a little along `w`
  have step : ∀ x y : Event, x 1 ≠ 0 → φ (x + y) - φ 0 = (φ x - φ 0) + (φ y - φ 0) := by
    intro x y hx
    obtain ⟨w, hw⟩ : ∃ w : Event, w = ![x 0 + 1, x 1] := ⟨_, rfl⟩
    have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        φ (x + (y + t • w)) - φ 0 = (φ x - φ 0) + (φ (y + t • w) - φ 0) := by
      filter_upwards [eventually_ne_zero (y 1) (x 1) hx,
        eventually_ne_zero (area x y) (-x 1) (neg_ne_zero.mpr hx)] with t h₁ h₂
      refine add_of_worldlines hi hs hx ?_ ?_
      · simpa [hw] using h₁
      · convert h₂ using 1
        simp only [area, hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
    simpa using eq_of_eventually (f := fun t => φ (x + (y + t • w)) - φ 0)
      (g := fun t => (φ x - φ 0) + (φ (y + t • w) - φ 0)) (by fun_prop) (by fun_prop) ev
  -- then in general: move `p` a little along the time axis
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      φ (p + t • ![0, 1] + q) - φ 0 = (φ (p + t • ![0, 1]) - φ 0) + (φ q - φ 0) := by
    filter_upwards [eventually_ne_zero (p 1) 1 one_ne_zero] with t ht
    exact step _ _ (by simpa using ht)
  simpa using eq_of_eventually (f := fun t => φ (p + t • ![0, 1] + q) - φ 0)
    (g := fun t => (φ (p + t • ![0, 1]) - φ 0) + (φ q - φ 0)) (by fun_prop) (by fun_prop) ev

/-- **Uniform motion looks uniform, so the change of frame is homogeneous.** A one-to-one
continuous map that sends the worldline of every uniform motion onto a straight line treats
every place and time alike. -/
theorem homogeneous_of_uniform_motion {φ : Event → Event} (hi : Function.Injective φ)
    (hc : Continuous φ) (hs : KeepsUniformMotion φ) : Homogeneous φ := by
  intro p q a
  have h₁ := additive_of_uniform_motion hi hc hs p a
  have h₂ := additive_of_uniform_motion hi hc hs q a
  calc φ (p + a) - φ (q + a) = (φ (p + a) - φ 0) - (φ (q + a) - φ 0) := by abel
    _ = φ p - φ q := by rw [h₁, h₂]; abel

/-- A one-to-one continuous map that keeps uniform motion and whose origin moves at `v` is a
change of frame in the sense of `IsFrameChange`. -/
theorem isFrameChange_of_uniform_motion {φ : Event → Event} {v : ℝ}
    (hi : Function.Injective φ) (hc : Continuous φ) (hs : KeepsUniformMotion φ)
    (ho : OriginMoves φ v) : IsFrameChange φ v :=
  ⟨homogeneous_of_uniform_motion hi hc hs, hc, ho⟩

/-! ## The second route can be met

Every invertible straight-line map is one-to-one, continuous and keeps uniform motion. So the
hypotheses of the second route are not empty: the changes of frame of Galileo and of Einstein
meet them. -/

/-- A matrix scales every signed area by its determinant. -/
theorem area_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (u w : Event) :
    area (M *ᵥ u) (M *ᵥ w) = M.det * area u w := by
  simp only [area, Matrix.mulVec_fin_two, Matrix.det_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **An invertible matrix keeps uniform motion.** If `N` undoes `M` on both sides, the map
`p ↦ M *ᵥ p` is one-to-one, continuous, and sends every straight line onto a straight line. -/
theorem keepsUniformMotion_mulVec {M N : Matrix (Fin 2) (Fin 2) ℝ} (hNM : N * M = 1)
    (hMN : M * N = 1) :
    Function.Injective (fun p : Event => M *ᵥ p) ∧ Continuous (fun p : Event => M *ᵥ p) ∧
      KeepsUniformMotion (fun p : Event => M *ᵥ p) := by
  have back : ∀ p : Event, N *ᵥ (M *ᵥ p) = p := fun p => by
    rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨fun p q hpq => by rw [← back p, ← back q]; exact congrArg (N *ᵥ ·) hpq,
    by fun_prop, fun p d hd => ⟨M *ᵥ p, M *ᵥ d, fun h0 => ?_, ?_⟩⟩
  · apply hd
    rw [← back d, h0, Matrix.mulVec_zero]
    rfl
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show area (M *ᵥ d) (M *ᵥ x - M *ᵥ p) = 0
      rw [← Matrix.mulVec_sub, area_mulVec, show area d (x - p) = 0 from hx, mul_zero]
    · intro hy
      have hy' : area (M *ᵥ d) (y - M *ᵥ p) = 0 := hy
      have hMy : M *ᵥ (N *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
      refine ⟨N *ᵥ y, ?_, hMy⟩
      rw [← hMy, ← Matrix.mulVec_sub, area_mulVec] at hy'
      exact (mul_eq_zero.mp hy').resolve_left hdet

/-- **Every `Frames` family that obeys the relativity principle meets the second route.** Each of
its changes of frame is one-to-one, continuous and keeps uniform motion. This covers Galileo's
rule (`galilean_relativity`) and Einstein's rule (`lorentz_relativity`). -/
theorem uniform_motion_mapsOf (F : Frames) (h : F.Relativity) (v : ℝ) (hv : v ∈ F.Vel) :
    Function.Injective (mapsOf F v) ∧ Continuous (mapsOf F v) ∧
      KeepsUniformMotion (mapsOf F v) := by
  have hNM : F.mat (-v) * F.mat v = 1 := by
    simpa using h.inv (-v) (h.neg_mem v hv)
  exact keepsUniformMotion_mulVec hNM (h.inv v hv)

end

end FromAxioms.FrameLines
