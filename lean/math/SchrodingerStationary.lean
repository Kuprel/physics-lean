import math.SchrodingerRate

/-!
# Bounded perturbations preserve self-adjointness and the domain

For stationary driving, uniqueness gives a one-parameter group. Compute
its maximal generator using the relative derivative, including the
converse implication on the domain. This proves the bounded perturbation
theorem for general self-adjoint operators.
-/
namespace Theory.SchrodingerMath.Interaction
noncomputable section
open Complex Stone Series
open scoped InnerProductSpace
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def addBounded (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E) : E →ₗ.[ℂ] E where
  domain := A.domain
  toFun := A.toFun + B.toLinearMap.comp A.domain.subtype

theorem add_graph (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E) (x y : E) :
    (x,y) ∈ (addBounded A B).graph ↔ (x,y - B x) ∈ A.graph := by
  rw [LinearPMap.mem_graph_iff,LinearPMap.mem_graph_iff]
  change (∃ z : A.domain, z.val = x ∧ A z + B z.val = y) ↔
    ∃ z : A.domain, z.val = x ∧ A z = y - B x
  exact exists_congr fun z => and_congr_right fun hx => by rw [← hx,eq_sub_iff_add_eq]

variable (F : Flow E) {B : E →L[ℂ] E} {T A : D → E} {ψ : ℝ → E}

theorem shift (q : Tested T A (fun _ => B) ψ) (s : ℝ) :
    Tested T A (fun _ => B) (fun t => ψ (t+s)) :=
  ⟨q.1.comp (continuous_id.add continuous_const),
   fun x t => HasDerivAt.comp_add_const t s (q.2 x (t+s))⟩

theorem free_graph (x y : E) :
    (x,y) ∈ (generator F).graph ↔ HasDerivAt (fun t => F.U t x) (-I • y) 0 := by
  simpa only [sub_zero] using (free_rate F x y 0).symm

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem stationary_drive (hb : B.toLinearMap.IsSymmetric) : Drive (fun _ => B) :=
  ⟨fun _ => continuous_const,fun _ => hb⟩

theorem stationary_add (hb : B.toLinearMap.IsSymmetric) (s t : ℝ) (x : E) :
    evolve F (fun _ => B) 0 x (s+t) =
      evolve F (fun _ => B) 0 (evolve F (fun _ => B) 0 x t) s := by
  have h := stationary_drive hb
  have p := solves F (domain_tests F) h.regular 0 x
  refine congrFun (Interaction.unique F (domain_tests F) h (shift p t)
    (solves F (domain_tests F) h.regular 0 _) (a := 0) ?_) s
  rw [zero_add,Interaction.initial F h.regular]

def stationary (hb : B.toLinearMap.IsSymmetric) : Flow E where
  U t := unitary F (stationary_drive hb) 0 t
  zero := Interaction.initial F (stationary_drive hb).regular 0
  add := stationary_add F hb
  strong x := (solves F (domain_tests F) (stationary_drive hb).regular 0 x).1

theorem stationary_group (hb : B.toLinearMap.IsSymmetric) (b : Tests F T A) (x : E) :
    Tested T A (fun _ => B) (fun t => (stationary F hb).U t x) :=
  solves F b (stationary_drive hb).regular 0 x

/-- The equality of operators includes equality of their full domains. -/
theorem stationary_generator (hb : B.toLinearMap.IsSymmetric) :
    generator (stationary F hb) = addBounded (generator F) B := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨x,y⟩
  rw [add_graph,free_graph]
  have eq := rate_iff F (domain_tests F) (stationary_drive hb).regular
    (stationary_group F hb (domain_tests F) x) 0 (y - B x)
  rw [(stationary F hb).zero,sub_add_cancel] at eq
  exact eq

/-- A general bounded perturbation theorem. -/
theorem bounded_perturbation {H : E →ₗ.[ℂ] E} (ha : IsSelfAdjoint H)
    (hb : B.toLinearMap.IsSymmetric) : IsSelfAdjoint (addBounded H B) := by
  obtain ⟨G,rfl,_⟩ := (StoneConverse.stone_iff H).mp ha
  rw [← stationary_generator G hb]
  exact Stone.self_adjoint _

theorem perturbation_iff (H : E →ₗ.[ℂ] E) (hb : B.toLinearMap.IsSymmetric) :
    IsSelfAdjoint (addBounded H B) ↔ IsSelfAdjoint H := by
  refine ⟨fun h => ?_,fun h => bounded_perturbation h hb⟩
  have cancel : addBounded (addBounded H B) (-B) = H := by
    apply LinearPMap.eq_of_eq_graph
    ext ⟨x,y⟩
    rw [add_graph,add_graph,neg_apply,sub_neg_eq_add,add_sub_cancel_right]
  rw [← cancel]
  apply bounded_perturbation h
  intro x y
  change ⟪-(B x),y⟫_ℂ = ⟪x,-(B y)⟫_ℂ
  rw [inner_neg_left,inner_neg_right]
  exact congrArg Neg.neg (hb x y)

theorem stationary_iff (hb : B.toLinearMap.IsSymmetric) (b : Tests F T A) :
    Tested T A (fun _ => B) ψ ↔ Weak (addBounded (generator F) B) ψ := by
  rw [← stationary_generator F hb,weak_iff_orbit]
  have q := stationary_group F hb b (ψ 0)
  constructor
  · intro p
    exact congrFun (Interaction.unique F b (stationary_drive hb) p q
      (a := 0) ((stationary F hb).zero _).symm)
  · intro e
    exact (funext e).symm ▸ q

/-- The initial domain condition is equivalent to differentiability at
any one time, and then gives differentiability at every time. -/
theorem stationary_domain (hb : B.toLinearMap.IsSymmetric) (b : Tests F T A)
    (q : Tested T A (fun _ => B) ψ) (t : ℝ) :
    DifferentiableAt ℝ ψ t ↔ ψ 0 ∈ (generator F).domain :=
  ((selfAdjoint_weak (bounded_perturbation (Stone.self_adjoint F) hb)
    (ψ 0)).2 ψ rfl ((stationary_iff F hb b).mp q) t).2

/-- Conservation of the full complex matrix element of the energy. -/
theorem energy (hb : B.toLinearMap.IsSymmetric) (b : Tests F T A)
    (q : Tested T A (fun _ => B) ψ) {y : E}
    (hy : (ψ 0,y) ∈ (addBounded (generator F) B).graph) (t : ℝ) :
    ∃ z, (ψ t,z) ∈ (addBounded (generator F) B).graph ∧
      ⟪ψ t,z⟫_ℂ = ⟪ψ 0,y⟫_ℂ ∧ ‖z‖ = ‖y‖ := by
  have w := (stationary_iff F hb b).mp q
  rw [← stationary_generator F hb] at w hy ⊢
  have eq := (weak_iff_orbit _ _).mp w t
  obtain ⟨x,hx,hv⟩ := LinearPMap.mem_graph_iff _ |>.mp hy
  change x.val = ψ 0 at hx
  change generator (stationary F hb) x = y at hv
  refine ⟨(stationary F hb).U t y,?_,?_,LinearIsometryEquiv.norm_map _ _⟩
  · rw [eq,← hx,← hv,← Stone.commute]
    exact (generator (stationary F hb)).mem_graph ⟨_,Stone.invariant _ x t⟩
  · rw [eq,LinearIsometryEquiv.inner_map_map]

end
end Theory.SchrodingerMath.Interaction
