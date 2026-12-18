import math.SchrodingerInteraction

/-!
# Driven evolution with an unbounded free part

Construct the global two-time propagator for any strongly continuous
bounded symmetric perturbation of a self-adjoint generator. The solution
is characterized by scalar equations on any dense invariant family of
free tests. No bound uniform over the real line is required.
-/
namespace Theory.SchrodingerMath.Interaction
noncomputable section
open Complex Stone Series
open scoped InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (F : Flow E) {V : ℝ → E →L[ℂ] E} {T A : D → E}

structure Drive (V : ℝ → E →L[ℂ] E) : Prop where
  regular : Regular V
  symmetric : ∀ t, (V t).toLinearMap.IsSymmetric

/-- The series is applied after moving to the interaction picture. -/
def coefficient (V : ℝ → E →L[ℂ] E) (t : ℝ) := -I • rotate F V t

def evolve (V : ℝ → E →L[ℂ] E) (a : ℝ) (x : E) : ℝ → E :=
  push F (solution (coefficient F V) a (F.U (-a) x))

theorem coefficient_regular (h : Regular V) : Regular (coefficient F V) :=
  fun x => continuous_const.smul (rotate_regular F h x)

theorem initial (h : Regular V) (a : ℝ) (x : E) : evolve F V a x a = x := by
  rw [evolve,push,Series.initial _ _ (coefficient_regular F h),← F.add,add_neg_cancel,F.zero]

theorem solves (b : Tests F T A) (h : Regular V) (a : ℝ) (x : E) :
    Tested T A V (evolve F V a x) :=
  from_picture F b (Series.rate a _ (coefficient_regular F h))

/-- In the original variables all overlaps are conserved, including
those between different initial conditions. -/
theorem invariant_overlap (b : Tests F T A) (h : Drive V) {ψ φ : ℝ → E}
    (p : Tested T A V ψ) (q : Tested T A V φ) (t a : ℝ) :
    ⟪ψ t,φ t⟫_ℂ = ⟪ψ a,φ a⟫_ℂ := by
  have eq := overlap (to_picture F b h.regular p) (to_picture F b h.regular q)
    (fun s => rotate_symm F h.symmetric s _ _) t a
  simpa only [pull,LinearIsometryEquiv.inner_map_map] using eq

theorem unique (b : Tests F T A) (h : Drive V) {ψ φ : ℝ → E}
    (p : Tested T A V ψ) (q : Tested T A V φ) {a : ℝ} (ha : ψ a = φ a) : ψ = φ := by
  funext t
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,
    invariant_overlap F b h p p t a,invariant_overlap F b h p q t a,
    invariant_overlap F b h q p t a,invariant_overlap F b h q q t a,ha,sub_self]

theorem driven_schrodinger (b : Tests F T A) (h : Drive V) (a : ℝ) (x : E) :
    ∃! ψ, ψ a = x ∧ Tested T A V ψ := by
  refine ⟨evolve F V a x,⟨initial F h.regular a x,solves F b h.regular a x⟩,fun ψ p => ?_⟩
  exact unique F b h p.2 (solves F b h.regular a x) (p.1.trans (initial F h.regular a x).symm)

/-- The whole free domain is one possible set of tests. -/
theorem domain_tests : Tests F (fun x : (generator F).domain => x.val)
    (fun x => generator F x) :=
  ⟨(Stone.dense F).mono (fun x hx => ⟨⟨x,hx⟩,rfl⟩),(generator F).mem_graph,
    fun x t => ⟨⟨_,Stone.invariant F x t⟩,rfl⟩⟩

/-- Enlarging the test set to the full domain leaves the same solutions. -/
theorem full_tests (b : Tests F T A) (h : Regular V) (ψ : ℝ → E) :
    Tested T A V ψ ↔ Tested (fun x : (generator F).domain => x.val) (fun x => generator F x) V ψ := by
  rw [picture_iff F b h,picture_iff F (domain_tests F) h]

theorem compose (h : Drive V) (a b t : ℝ) (x : E) :
    evolve F V b (evolve F V a x b) t = evolve F V a x t :=
  congrFun (unique F (domain_tests F) h (solves F (domain_tests F) h.regular b _)
    (solves F (domain_tests F) h.regular a x) (initial F h.regular b _)) t

theorem preserves (h : Drive V) (a t : ℝ) (x y : E) :
    ⟪evolve F V a x t,evolve F V a y t⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [invariant_overlap F (domain_tests F) h (solves F (domain_tests F) h.regular a x)
    (solves F (domain_tests F) h.regular a y) t a,initial F h.regular,initial F h.regular]

theorem backwards (h : Drive V) (a t : ℝ) (x : E) :
    evolve F V t (evolve F V a x t) a = x := by
  rw [compose F h,initial F h.regular]

/-- Surjectivity comes from solving backward. Linearity follows by
testing against the range and using the conserved overlaps. -/
def unitary (h : Drive V) (a t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun x := evolve F V a x t
  invFun y := evolve F V t y a
  left_inv := backwards F h a t
  right_inv := backwards F h t a
  map_add' := by
    intro x y
    apply ext_inner_left ℂ
    intro z
    obtain ⟨w,rfl⟩ : ∃ w, z = evolve F V a w t := ⟨_,(backwards F h t a z).symm⟩
    rw [inner_add_right,preserves F h,preserves F h,preserves F h,inner_add_right]
  map_smul' := by
    intro c x
    apply ext_inner_left ℂ
    intro z
    obtain ⟨w,rfl⟩ : ∃ w, z = evolve F V a w t := ⟨_,(backwards F h t a z).symm⟩
    rw [inner_smul_right,preserves F h,preserves F h,inner_smul_right,RingHom.id_apply]
  norm_map' := by
    intro x
    change ‖evolve F V a x t‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) x,preserves F h]

theorem unitary_apply (h : Drive V) (a t : ℝ) (x : E) :
    unitary F h a t x = evolve F V a x t := rfl

/-- The propagator is determined by just the scalar equations and
its diagonal values. -/
theorem propagator (b : Tests F T A) (h : Drive V) :
    ∃! U : ℝ → ℝ → E ≃ₗᵢ[ℂ] E, (∀ a x, U a a x = x) ∧
      (∀ a x, Tested T A V (fun t => U a t x)) ∧
      ∀ a s t x, U s t (U a s x) = U a t x := by
  refine ⟨unitary F h,⟨initial F h.regular,solves F b h.regular,compose F h⟩,?_⟩
  intro U p
  funext a t
  ext x
  exact congrFun (unique F b h (p.2.1 a x) (solves F b h.regular a x)
    ((p.1 a x).trans (initial F h.regular a x).symm)) t

end
end Theory.SchrodingerMath.Interaction
