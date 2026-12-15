import FromAxioms.OrbitTranslation

/-!
# Irreducibility passes to the internal action

Two internal vectors orthogonal under every little-group motion would
give two wave packets orthogonal under the full Poincaré action. This
contradicts irreducibility of the original particle.
-/

namespace FromAxioms.LittleCyclic
open MeasureTheory Filter SpinFrame SpinPoincare Wigner FrameChange
open HaarOrbit SharpMass ShellDensity OrbitValue LittleFiber ShellPackets
open OrbitTransform OrbitUnitary SpinWave CyclicIsometry
open scoped ENNReal
noncomputable section

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Unitary (G : Type*) [Group G] (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] := G →* (V ≃ₗᵢ[ℂ] V)

variable {G : Type*} [Group G] {V : Unitary G H}

def Cyclic (V : Unitary G H) := ∀ x : H, x ≠ 0 → Total (fun g => V g x)

theorem of_irreducible (irr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
    (∀ g, ∀ x ∈ S, V g x ∈ S) → S = ⊥ ∨ S = ⊤) : Cyclic V := by
  intro x hx
  let S : Submodule ℂ H :=
    { carrier := {v | ∀ g, inner ℂ (V g x) v = 0}
      zero_mem' := by simp
      add_mem' := fun {_ _} hy hz i => by rw [inner_add_right,hy,hz,zero_add]
      smul_mem' := fun a y hy i => by rw [inner_smul_right,hy,mul_zero] }
  have c : IsClosed (S : Set H) := by
    change IsClosed {v | ∀ g, inner ℂ (V g x) v = 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have i (g : G) (y : H) (hy : y ∈ S) : V g y ∈ S := by
    intro a
    have m : V a x = V g (V (g⁻¹ * a) x) := by
      change _ = (V g * V (g⁻¹ * a)) x
      rw [← map_mul,mul_inv_cancel_left]
    rw [m,(V g).inner_map_map]
    exact hy _
  have n : S ≠ ⊤ := by
    intro e
    have b : x ∈ S := e.symm ▸ Submodule.mem_top
    have z : inner ℂ (V 1 x) x = 0 := b 1
    rw [map_one] at z
    exact hx (inner_self_eq_zero.mp z)
  intro y hy
  have q : y ∈ S := hy
  rwa [(irr S c i).resolve_right n,Submodule.mem_bot] at q

theorem irreducible [CompleteSpace H] (cyc : Cyclic V) (S : Submodule ℂ H)
    (c : IsClosed (S : Set H)) (inv : ∀ g, ∀ x ∈ S, V g x ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases e : S = ⊥
  · exact .inl e
  obtain ⟨x,hx,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  exact .inr (full (cyc x n) c (fun g => inv g x hx))

variable {U : SharpMass.Action H} {h : Eligible U} {O : Orbit h}

theorem region (O : Orbit h) : Region O.measure := by
  have e := O.standard
  generalize O.measure = ν at e ⊢
  generalize O.mass = t at ν
  rcases e with ⟨pos,rfl⟩ | ⟨rfl,rfl⟩
  · exact rest_region pos
  · exact light_region

variable [CompleteSpace H] {k : Shell O.mass} (L : Section k)

theorem cyclic : Cyclic (rep L) := by
  intro x hx y hy
  obtain ⟨s,hs,hp,hf⟩ := region O
  let f (v : Fiber L) := indicatorConstLp 2 hs hf.ne v
  let T := transform L
  let w (v : Fiber L) := T.symm (f v)
  have eq (v : Fiber L) : ⇑(T (w v)) =ᵐ[O.measure] s.indicator (fun _ => v) := by
    rw [show T (w v) = f v from T.apply_symm_apply _]
    exact indicatorConstLp_coeFn
  have zero (v : Fiber L) (z : w v = 0) : v = 0 := by
    have b := eq v
    rw [z,map_zero] at b
    obtain ⟨p,m,u,d⟩ := inside hp (b.and (Lp.coeFn_zero (Fiber L) 2 O.measure))
    rw [Set.indicator_of_mem m] at u
    exact u.symm.trans d
  apply zero
  apply of_irreducible h.irreducible _ (fun e => hx (zero x e))
  intro g
  rw [← T.inner_map_map,L2.inner_def]
  apply integral_eq_zero_of_ae
  have inv := (shell_properties O).2.2 g.linear⁻¹
  filter_upwards [OrbitTranslation.induced L g (w x),inv.quasiMeasurePreserving.ae (eq x),
    eq y] with p a b d
  change T (U g (w x)) p = phase g.shift p •
    rep L (residual L p g.linear) (T (w x) (g.linear⁻¹ • p)) at a
  rw [a,b,d,inner_smul_left]
  by_cases i : p ∈ s <;> by_cases j : g.linear⁻¹ • p ∈ s <;>
    simp [Set.indicator,i,j,hy]

/-- Unitary induction from an irreducible action at a reference momentum. -/
structure Realization (U : SharpMass.Action H) {m : ℝ} {p : Shell m}
    (M : Section p) (μ : Measure (Shell m)) where
  F : Type u
  [norm : NormedAddCommGroup F]
  [innerSpace : InnerProductSpace ℂ F]
  [complete : CompleteSpace F]
  [nonzero : Nontrivial F]
  D : Unitary (Little p) F
  strong : ∀ v, Continuous fun a => D a v
  irreducible : Cyclic D
  T : H ≃ₗᵢ[ℂ] Lp F 2 μ
  action : ∀ g x, ∀ᵐ q ∂μ, T (U g x) q =
    phase g.shift q • D (residual M q g.linear) (T x (g.linear⁻¹ • q))

attribute [instance] Realization.norm Realization.innerSpace Realization.complete Realization.nonzero

def recovered : Realization U L O.measure where
  F := Fiber L
  nonzero := LittleFiber.nontrivial L
  D := rep L
  strong := LittleFiber.strong L
  irreducible := cyclic L
  T := transform L
  action := OrbitTranslation.induced L

theorem induction_theorem (h : Eligible U) :
    (∃ (m : ℝ) (hm : 0 < m), Nonempty (Realization U (restFrames hm) (ShellMeasure.massive hm))) ∨
    Nonempty (Realization U lightFrames ShellMeasure.light) := by
  obtain ⟨O⟩ := ShellDensity.orbit h
  have r (k : Shell O.mass) (L : Section k) : Nonempty (Realization U L O.measure) :=
    ⟨recovered L⟩
  have e := O.standard
  generalize O.measure = ν at e r
  generalize O.mass = t at ν
  rcases e with ⟨pos,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨_,pos,r _ _⟩
  · exact .inr (r _ _)
end
end FromAxioms.LittleCyclic
