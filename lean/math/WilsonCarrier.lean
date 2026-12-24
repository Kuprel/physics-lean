import math.WilsonField

/-!
# A current with its transport

Let A be a function of the links in the slab 0 ≤ x_a ≤ 1 whose values are isometries of a Euclidean
space E, and let m be a function of these links with values in E. The reflection of the slab maps A
to its inverse and m to -Am (`Cocycle`). The sum of the transported currents over T translates is

  S_T(x) = m(x) + A(x)⁻¹ S_{T-1}(x')      (`walk`),

where x' is x shifted by one step. The reflection of the slab 0 ≤ x_a ≤ T maps S_T to -A_T S_T,
where A_T is the product of the transports (`walk_turn`). So S_{2n} has the norm of the difference
of S_n and its mirror image (`walk_double`).
-/

set_option autoImplicit false

namespace Theory.WilsonCarrier
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonAxial Theory.WilsonField
noncomputable section

/-! ## Functions of finitely many links -/

section
variable [Extra] {H A B C : Type} {p q : Cell → Prop}

theorem needs_mono {f : (Cell → H) → A} (h : Needs p f) (k : ∀ e, p e → q e) : Needs q f := by
  obtain ⟨s,up,use⟩ := h
  exact ⟨s,fun e he => k e (up e he),use⟩

theorem needs_const (c : A) : Needs (H := H) p fun _ => c := ⟨∅,by simp,fun _ _ _ => rfl⟩

theorem needs_map {f : (Cell → H) → A} (h : Needs p f) (φ : A → B) : Needs p fun x => φ (f x) := by
  obtain ⟨s,up,use⟩ := h
  exact ⟨s,up,fun x y k => congrArg φ (use x y k)⟩

theorem needs_two {f : (Cell → H) → A} {g : (Cell → H) → B} (hf : Needs p f) (hg : Needs p g)
    (φ : A → B → C) : Needs p fun x => φ (f x) (g x) := by
  classical
  obtain ⟨s,a,b⟩ := hf
  obtain ⟨t,c,d⟩ := hg
  refine ⟨s ∪ t,fun e he => (Finset.mem_union.mp he).elim (a e) (c e),fun x y k => ?_⟩
  exact congrArg₂ φ (b x y fun e he => k e (Finset.mem_union_left _ he))
    (d x y fun e he => k e (Finset.mem_union_right _ he))

theorem needs_shift {f : (Cell → H) → A} (h : Needs p f) (v : Axis → ℤ)
    (k : ∀ e : Cell, p e → q (e.1 + v,e.2)) : Needs q fun x => f (shift v x) := by
  classical
  obtain ⟨s,a,b⟩ := h
  refine ⟨s.image fun e => (e.1 + v,e.2),fun e he => ?_,fun x y u => b _ _ fun e he =>
    u (e.1 + v,e.2) (Finset.mem_image_of_mem _ he)⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  exact k i (a i hi)

end

/-! ## Translations and reflections along an axis -/

section
variable [Extra] {G : Type}

theorem shift_add (v w : Axis → ℤ) (x : Cell → G) : shift v (shift w x) = shift (v+w) x := by
  funext e
  exact congrArg (fun k => x (k,e.2)) (add_assoc _ _ _)

theorem shift_none (x : Cell → G) : shift 0 x = x := by
  funext e
  exact congrArg (fun k => x (k,e.2)) (add_zero _)

/-- The next step after n steps. -/
theorem shift_succ (a : Axis) (n : ℕ) (x : Cell → G) :
    shift (n • unit a) (shift (unit a) x) = shift ((n+1) • unit a) x := by
  rw [shift_add,succ_nsmul]

variable [Group G]

theorem turnSlab_zero (a : Axis) (x : Cell → G) : turnSlab a 0 x = reflectAlong a x := by
  rw [turnSlab,zero_smul,shift_none]

theorem turnSlab_one (a : Axis) (x : Cell → G) :
    turnSlab a 1 x = reflectAlong a (shift (unit a) x) := by rw [turnSlab,one_smul]

theorem turnSlab_last (a : Axis) (n : ℕ) (x : Cell → G) :
    turnSlab a (n+1) x = turnSlab a 1 (shift (n • unit a) x) := by
  rw [turnSlab_one,shift_add,turnSlab,succ_nsmul']

/-- One step after the reflection of a slab. -/
theorem shift_turnSlab (a : Axis) (n : ℕ) (x : Cell → G) :
    shift (unit a) (turnSlab a (n+1) x) = turnSlab a n x := by
  have key (v : Axis → ℤ) (s t : ℤ) (h : s = t - 1) :
      Function.update (v + unit a) a s + (n+1) • unit a = Function.update v a t + n • unit a := by
    funext i
    by_cases k : i = a
    · subst k
      simp [unit,h]
    simp [unit,k]
  funext e
  have c : (e.1 + unit a) a = e.1 a + 1 := by simp [unit]
  change reflectAlong a (shift ((n+1) • unit a) x) (e.1 + unit a,e.2) =
    reflectAlong a (shift (n • unit a) x) e
  unfold reflectAlong shift
  dsimp only
  rw [c]
  split_ifs with h
  · rw [key e.1 _ (-(e.1 a) - 1) (by ring)]
  · rw [key e.1 _ (-(e.1 a)) (by ring)]

end

/-! ## The walk -/

section
variable [Extra] {G E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (a : Axis) (A : (Cell → G) → E ≃ₗᵢ[ℝ] E) (m : (Cell → G) → E)

/-- The sum of the transported currents. -/
def walk : ℕ → (Cell → G) → E
  | 0, _ => 0
  | T+1, x => m x + (A x).symm (walk T (shift (unit a) x))

/-- The product of the transports. -/
def flow : ℕ → (Cell → G) → E ≃ₗᵢ[ℝ] E
  | 0, _ => LinearIsometryEquiv.refl ℝ E
  | T+1, x => (A x).trans (flow T (shift (unit a) x))

variable {a A m}

theorem walk_add (n k : ℕ) (x : Cell → G) : walk a A m (n+k) x =
    walk a A m n x + (flow a A n x).symm (walk a A m k (shift (n • unit a) x)) := by
  induction n generalizing x with
  | zero =>
    rw [zero_add,zero_smul,shift_none,walk,flow,zero_add]
    rfl
  | succ n ih =>
    rw [show n+1+k = n+k+1 by ring,walk,ih,shift_succ,walk,flow,map_add,add_assoc]
    rfl

theorem walk_last (n : ℕ) (x : Cell → G) : walk a A m (n+1) x =
    walk a A m n x + (flow a A n x).symm (m (shift (n • unit a) x)) := by
  rw [walk_add,walk,walk,map_zero,add_zero]

theorem flow_last (n : ℕ) (x : Cell → G) :
    flow a A (n+1) x = (flow a A n x).trans (A (shift (n • unit a) x)) := by
  induction n generalizing x with
  | zero =>
    rw [flow,flow,flow,zero_smul,shift_none]
    rfl
  | succ n ih =>
    rw [flow,ih,shift_succ,flow]
    rfl

end

section
variable [Extra] {G E : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- A current m with the transport A. The reflection of the slab maps A to its inverse and m
to -Am. -/
structure Cocycle (a : Axis) (A : (Cell → G) → E ≃ₗᵢ[ℝ] E) (m : (Cell → G) → E) : Prop where
  contA : Continuous fun p : (Cell → G) × E => A p.1 p.2
  contm : Continuous m
  slabA : Needs (InSlab a 1) A
  slabm : Needs (InSlab a 1) m
  turnA : ∀ x, A (turnSlab a 1 x) = (A x).symm
  turnm : ∀ x, m (turnSlab a 1 x) = -(A x (m x))

variable {a : Axis} {A : (Cell → G) → E ≃ₗᵢ[ℝ] E} {m : (Cell → G) → E}

/-- **The reflection of a slab changes the sign of the walk.** -/
theorem Cocycle.walk_turn (c : Cocycle a A m) (n : ℕ) (x : Cell → G) :
    walk a A m n (turnSlab a n x) = -(flow a A n x (walk a A m n x)) := by
  induction n with
  | zero => rw [walk,walk,map_zero,neg_zero]
  | succ n ih =>
    rw [walk,shift_turnSlab,ih,turnSlab_last,c.turnm,c.turnA,flow_last,walk_last]
    simp only [LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.trans_apply,map_add,map_neg,
      LinearIsometryEquiv.apply_symm_apply]
    abel

/-- **Twice as many steps.** -/
theorem Cocycle.walk_double (c : Cocycle a A m) (n : ℕ) (x : Cell → G) :
    ‖walk a A m (n+n) x‖ = ‖walk a A m n (shift (n • unit a) x) -
      walk a A m n (reflectAlong a (shift (n • unit a) x))‖ := by
  have h := c.walk_turn n x
  rw [turnSlab] at h
  rw [h,walk_add,← (flow a A n x).norm_map,map_add,LinearIsometryEquiv.apply_symm_apply,
    sub_neg_eq_add,add_comm]

/-- The walk uses only the links on one side. -/
theorem Cocycle.walk_needs (c : Cocycle a A m) (n : ℕ) :
    Needs (fun e => 0 ≤ e.1 a) (walk a A m n) := by
  induction n with
  | zero => exact needs_const 0
  | succ n ih =>
    have h1 := needs_mono (q := fun e => 0 ≤ e.1 a) c.slabm fun _ h => h.1
    have h2 := needs_mono (q := fun e => 0 ≤ e.1 a) c.slabA fun _ h => h.1
    have h3 := needs_shift (q := fun e => 0 ≤ e.1 a) ih (unit a) fun e h => by
      simp only [Pi.add_apply,unit,Pi.single_eq_same]
      omega
    exact needs_two h1 (needs_two h2 h3 fun A z => A.symm z) fun y z => y + z

variable [IsTopologicalGroup G]

theorem turnSlab_cont (a : Axis) (n : ℕ) : Continuous (turnSlab (H := G) a n) :=
  (along_cont a).comp (shift_cont _)

theorem Cocycle.contA' (c : Cocycle a A m) :
    Continuous fun p : (Cell → G) × E => (A p.1).symm p.2 := by
  simp only [← c.turnA]
  exact c.contA.comp (((turnSlab_cont a 1).comp continuous_fst).prodMk continuous_snd)

theorem Cocycle.walk_cont (c : Cocycle a A m) (n : ℕ) : Continuous (walk a A m n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact c.contm.add (c.contA'.comp (continuous_id.prodMk (ih.comp (shift_cont _))))

end

end
end Theory.WilsonCarrier
