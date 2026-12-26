import math.Ehrenfest

/-!
# Time evolution on the domain of regular packets

The compact operator domain and a domain stable under evolution play
different roles. Use all initial values of regular strong solutions for
the latter. Symmetry gives uniqueness, so time translation induces
a reversible inner-product-preserving linear flow on this space.
This does not assume or assert global existence for every Schwartz datum.
-/
namespace Theory.EhrenfestFlow
noncomputable section
open ForceVariance MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff
open PacketOperators PacketHamiltonian Filter Topology
variable {V : Space → ℝ} {B L m : ℝ}

open Ehrenfest
variable {h : Regular V B L} {ψ χ : ℝ → Packet}

theorem overlap (u : Evolves h m ψ) (w : Evolves h m χ) (s t : ℝ) :
    bracket (ψ s) (χ s) = bracket (ψ t) (χ t) := by
  have hd (r) : HasDerivAt (fun a => bracket (ψ a) (χ a)) 0 r := by
    apply ((u.equation r).inner ℂ (w.equation r)).congr_deriv
    rw [inner_smul_right, inner_smul_left, map_neg, Complex.conj_I, PacketHamiltonian.symmetric]
    ring
  exact is_const_of_deriv_eq_zero (f := fun a => bracket (ψ a) (χ a))
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t

theorem unique (u : Evolves h m ψ) (w : Evolves h m χ) {s : ℝ} (hs : ψ s = χ s) : ψ = χ := by
  funext t
  apply SchwartzMap.injective_toLp (E := Space) (F := ℂ) two_ne_zero volume
  change state (ψ t) = state (χ t)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  change bracket (ψ t) (ψ t) - bracket (ψ t) (χ t) -
    (bracket (χ t) (ψ t) - bracket (χ t) (χ t)) = 0
  rw [overlap u u t s, overlap u w t s, overlap w u t s, overlap w w t s, hs]
  abel

theorem translate (u : Evolves h m ψ) (s : ℝ) : Evolves h m (fun t => ψ (t+s)) :=
  ⟨fun t => (u.equation (t+s)).comp_add_const t s,
    fun j => (u.position j).comp (continuous_id.add continuous_const),
    fun j => (u.impulse j).comp (continuous_id.add continuous_const)⟩

theorem h_add (h : Regular V B L) (m : ℝ) (f g : Packet) :
    hamiltonian h m (f+g) = hamiltonian h m f + hamiltonian h m g := by
  apply Lp.ext
  filter_upwards [represented h m (f+g), Lp.coeFn_add (hamiltonian h m f) (hamiltonian h m g),
    represented h m f, represented h m g] with x hfg ha hf hg
  rw [hfg, ha, Pi.add_apply, hf, hg]
  simp only [kinetic, ← SchwartzMap.laplacianCLM_eq ℂ, map_add, smul_add,
    PacketDomain.interaction, add_apply, mul_add]
  abel

theorem h_smul (h : Regular V B L) (m : ℝ) (f : Packet) (c : ℂ) :
    hamiltonian h m (c • f) = c • hamiltonian h m f := by
  apply Lp.ext
  filter_upwards [represented h m (c • f), Lp.coeFn_smul c (hamiltonian h m f),
    represented h m f] with x hc ha hf
  rw [hc, ha, Pi.smul_apply, hf]
  simp only [kinetic, ← SchwartzMap.laplacianCLM_eq ℂ, map_smul, PacketDomain.interaction,
    smul_apply, smul_eq_mul]
  ring

theorem add (u : Evolves h m ψ) (w : Evolves h m χ) : Evolves h m (ψ + χ) := by
  constructor
  · intro t
    simp only [Pi.add_apply, map_add, h_add, smul_add]
    exact (u.equation t).add (w.equation t)
  · intro j
    simp only [Pi.add_apply, X, map_add]
    exact (u.position j).add (w.position j)
  · intro j
    simp only [Pi.add_apply, P, lineDerivOp_add, smul_add, map_add]
    exact (u.impulse j).add (w.impulse j)

theorem scale (u : Evolves h m ψ) (c : ℂ) : Evolves h m (c • ψ) := by
  constructor
  · intro t
    simp only [Pi.smul_apply, map_smul, h_smul]
    rw [smul_comm]
    exact (u.equation t).const_smul c
  · intro j
    simp only [Pi.smul_apply, X, map_smul]
    exact (u.position j).const_smul c
  · intro j
    simp only [Pi.smul_apply, P, lineDerivOp_smul, map_smul]
    simp_rw [smul_comm (-Complex.I) c]
    refine ((u.impulse j).const_smul c).congr fun s => ?_
    simp only [Pi.smul_apply, P, map_smul]

theorem stationary (h : Regular V B L) (m : ℝ) : Evolves h m (fun _ => 0) := by
  have hz : hamiltonian h m 0 = 0 := by simpa using (h_smul h m 0 0)
  exact ⟨fun t => by rw [hz, smul_zero]; exact hasDerivAt_const _ _,
    fun _ => continuous_const, fun _ => continuous_const⟩

def domain (h : Regular V B L) (m : ℝ) : Submodule ℂ Packet where
  carrier := {f | ∃ ψ, Evolves h m ψ ∧ ψ 0 = f}
  zero_mem' := ⟨_, stationary h m, rfl⟩
  add_mem' := by
    rintro _ _ ⟨ψ,u,rfl⟩ ⟨χ,w,rfl⟩
    exact ⟨_, add u w, rfl⟩
  smul_mem' := by
    rintro c _ ⟨ψ,u,rfl⟩
    exact ⟨_, scale u c, rfl⟩

def path (f : domain h m) : ℝ → Packet := Classical.choose f.property

theorem solution (f : domain h m) : Evolves h m (path f) ∧ path f 0 = f.val :=
  Classical.choose_spec f.property

theorem in_domain (u : Evolves h m ψ) (t : ℝ) : ψ t ∈ domain h m :=
  ⟨_, translate u t, by simp⟩

def flow (h : Regular V B L) (m t : ℝ) : domain h m →ₗ[ℂ] domain h m where
  toFun f := ⟨path f t, in_domain (solution f).1 t⟩
  map_add' f g := by
    apply Subtype.ext
    exact congrFun (unique (solution (f+g)).1 (add (solution f).1 (solution g).1)
      (s := 0) (by simp [(solution _).2])) t
  map_smul' c f := by
    apply Subtype.ext
    exact congrFun (unique (solution (c • f)).1 (scale (solution f).1 c)
      (s := 0) (by simp [(solution _).2])) t

theorem flow_zero (f : domain h m) : flow h m 0 f = f :=
  Subtype.ext (solution f).2

theorem flow_add (f : domain h m) (s t : ℝ) :
    flow h m s (flow h m t f) = flow h m (s+t) f := by
  have he : path (flow h m t f) 0 = path f (0+t) := by
    rw [(solution _).2, zero_add]
    rfl
  exact Subtype.ext (congrFun (unique (solution _).1 (translate (solution f).1 t) he) s)

theorem reversible (f : domain h m) (t : ℝ) : flow h m (-t) (flow h m t f) = f := by
  rw [flow_add, neg_add_cancel, flow_zero]

theorem isometry (f g : domain h m) (t : ℝ) :
    bracket (flow h m t f) (flow h m t g) = bracket f g := by
  have he := overlap (solution f).1 (solution g).1 t 0
  rw [(solution f).2, (solution g).2] at he
  exact he

/-- The two equations on an evolution-invariant domain, and the error
in Newton's equation for the center of the same normalized packet. -/
theorem on_domain (hm : 0 < m) (f : domain h m) (hf : ∫ x, density f x = 1) (t : ℝ) :
    let q := fun s => center (flow h m s f)
    let p := fun s => momentum (flow h m s f)
    let ρ := density (flow h m t f)
    m • deriv q t = p t ∧ deriv p t = mean ρ (force V) ∧
    m • deriv (deriv q) t = mean ρ (force V) ∧
    ‖m • deriv (deriv q) t - force V (q t)‖ ≤ L * Real.sqrt (variance ρ) := by
  have u := (solution f).1
  have hs := equations hm u (by rw [(solution f).2]; exact hf) t
  have ha := acceleration hm u t
  refine ⟨hs.1, hs.2.1, ha, ?_⟩
  change ‖m • deriv (deriv (fun s => center (path f s))) t - force V (center (path f t))‖ ≤ _
  rw [ha, ← hs.2.1]
  exact hs.2.2

end
end Theory.EhrenfestFlow
