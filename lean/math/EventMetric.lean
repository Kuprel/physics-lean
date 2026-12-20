import math.EventDirections

/-!
# Signed squared lengths and polarization from the table

The parameter used to probe a direction is a real variable of a limit.
It need not be given on the event set. No value is assigned to the
square until existence and uniqueness have been proved.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set

variable {E : Type*} {D : Table E} {p : E}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem Patch.separates (C : Patch D p V) {y : E} (e : D p = D y) : p = y := by
  let _ := topology D
  have a : Tendsto C.read (𝓝 y) (𝓝 (C.read p)) := by
    change Tendsto C.read (near D y) _
    rw [← near_same D e]
    exact C.continuous
  have b : ∀ᶠ x in 𝓝 y, C.write (C.read x) = x := by
    change ∀ᶠ x in near D y, C.write (C.read x) = x
    rw [← near_same D e]
    exact C.left
  have c : C.read y = C.read p := by
    have u : Tendsto C.read (pure y) (𝓝 (C.read y)) := by
      rw [Tendsto,Filter.map_pure]; exact pure_le_nhds _
    exact tendsto_nhds_unique u (a.mono_left (pure_le_nhds _))
  simpa only [c,C.base] using b.self_of_nhds

def Measures (v : Tangent D p) (s : ℝ) : Prop :=
  ∃ c : Path D p, c.velocity = v ∧
    Tendsto (fun t => D (c.run t) p / t^2) (𝓝[≠] 0) (𝓝 s)

def Regular (D : Table E) (p : E) : Prop :=
  ∀ v : Tangent D p, ∃! s, Measures v s

namespace Regular
variable (h : Regular D p)

def square (v : Tangent D p) : ℝ := (h v).exists.choose

theorem measured (v : Tangent D p) : Measures v (h.square v) := (h v).exists.choose_spec

theorem square_eq {v : Tangent D p} {s : ℝ} (a : Measures v s) :
    h.square v = s := (h v).unique (h.measured v) a

def pair (v w : Tangent D p) : ℝ := (h.square (v+w) - h.square v - h.square w) / 2

theorem pair_symm (v w : Tangent D p) : h.pair v w = h.pair w v := by
  unfold pair
  rw [add_comm v w]
  ring

theorem self_nonneg {P : Table E} (valid : Valid P) (diag : ∀ x, P x x = 1)
    (r : Regular (contrast P) p) (v : Tangent (contrast P) p) : 0 ≤ r.square v := by
  obtain ⟨c,_,a⟩ := r.measured v
  exact ge_of_tendsto a (Eventually.of_forall fun t =>
    div_nonneg (self_nonnegative P valid diag _ _) (sq_nonneg t))

end Regular

namespace Patch
variable {C : Patch D p V} {B : Patch D p W} {q : V → ℝ} {r : W → ℝ}

def Gives (C : Patch D p V) (q : V → ℝ) : Prop :=
  ∀ c : Path D p, Tendsto (fun t => D (c.run t) p / t^2) (𝓝[≠] 0) (𝓝 (q (C.vector c)))

theorem Gives.measures_iff (h : C.Gives q) (v : V) (s : ℝ) :
    Measures (C.tangentEquiv v) s ↔ s = q v := by
  constructor
  · rintro ⟨c,e,k⟩
    have a : C.vector c = v := C.tangentEquiv.injective ((C.velocity_eq c).trans e)
    rw [← a]
    exact tendsto_nhds_unique k (h c)
  · rintro rfl
    refine ⟨C.line v,C.line_velocity v,?_⟩
    simpa only [C.vector_line] using h (C.line v)

theorem Gives.regular (h : C.Gives q) : Regular D p := by
  intro v
  obtain ⟨u,rfl⟩ := C.tangentEquiv.surjective v
  exact ⟨q u,(h.measures_iff _ _).mpr rfl,fun _ => (h.measures_iff _ _).mp⟩

theorem Gives.square (h : C.Gives q) (a : Regular D p) (v : V) :
    a.square (C.tangentEquiv v) = q v :=
  (h.measures_iff v _).mp (a.measured _)

theorem Gives.isometry (h : C.Gives q) (k : B.Gives r) (v : V) :
    r (C.jac B v) = q v := by
  rw [← k.square h.regular, C.change_tangent, h.square]

theorem slope (C : Patch D p V) (c : Path D p) :
    Tendsto (fun t : ℝ => t⁻¹ • (C.read (c.run t) - C.read p)) (𝓝[≠] 0)
      (𝓝 (C.vector c)) := by
  simpa only [zero_add,Function.comp_apply,c.through] using (C.path_rate c).tendsto_slope_zero

/-- A local quadratic expansion suffices. The quadratic coefficient
may depend on both endpoints, continuously at the diagonal. -/
theorem gives_of_expansion (C : Patch D p V) (Q : E → V → ℝ)
    (scale : ∀ x (a : ℝ) v, Q x (a • v) = a^2 * Q x v)
    (cont : ∀ v, Tendsto (fun z : E × V => Q z.1 z.2) ((near D p) ×ˢ (𝓝 v)) (𝓝 (Q p v)))
    (expansion : ∀ᶠ x in near D p, D x p = Q x (C.read x - C.read p)) :
    C.Gives (Q p) := by
  intro c
  have a : Tendsto c.run (𝓝[≠] 0) (near D p) := by
    simpa only [c.through] using c.plot.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply ((cont _).comp (a.prodMk (C.slope c))).congr'
  filter_upwards [a.eventually expansion] with t ht
  simp only [Function.comp_apply,scale,ht,inv_pow,div_eq_mul_inv,mul_comm]

end Patch
end
end Theory.EventGeometry
