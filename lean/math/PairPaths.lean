import math.PairOperators
import math.QuantumLinks
import math.PureReachability

/-!
# Testing paths on pure products

A family of linear maps in finite dimension is norm continuous exactly
when its action is continuous on any spanning set. For two bits we can
choose fifteen such probes from the signed coordinate products. If the
available affine maps fix the origin, the same probes detect paths in
the realized group, without choosing any paths of device labels.
-/

namespace Theory.PairOperators
noncomputable section
open Set Matrix ThreeDimensions TwoBits PairFromModel PairCenter
open scoped Matrix.Norms.Elementwise

theorem operator_iff {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace T] {P : Set V}
    (sp : Submodule.span ℝ P = ⊤) (f : T → V →L[ℝ] V) :
    Continuous f ↔ ∀ x ∈ P, Continuous fun t => f t x := by
  refine ⟨fun c x _ => c.clm_apply continuous_const,?_⟩
  intro c
  obtain ⟨b,hb,sb,lin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ P
  let B := Module.Basis.mk lin (show ⊤ ≤ Submodule.span ℝ (Set.range b) by rw [sb,sp])
  let U : (V →L[ℝ] V) →ₗ[ℝ] (Fin (Module.finrank ℝ (Submodule.span ℝ P)) → V) := {
    toFun := fun g i => g (b i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective U := by
    intro g h e
    have eq : g.toLinearMap = h.toLinearMap := by
      refine B.ext fun i => ?_
      rw [show B i = b i from Module.Basis.mk_apply _ _ _]
      exact congrFun e i
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun eq x
  have eq : f = U.leftInverse ∘ (fun t => U (f t)) :=
    funext fun _ => (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) _).symm
  rw [eq]
  exact U.leftInverse.continuous_of_finiteDimensional.comp
    (continuous_pi fun i => c (b i) (hb i))

/-- Paths to two points from a common preparation give transport between
them. Right translation by a fixed inverse is enough. The device names
need no topology. -/
theorem via_reference {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group G] (ρ : G →* (V →L[ℝ] V)) {x y z : V} {u v : range ρ}
    (p : Joined (⟨1,1,map_one ρ⟩ : range ρ) u) (hx : u.val z = x)
    (q : Joined (⟨1,1,map_one ρ⟩ : range ρ) v) (hy : v.val z = y) :
    ∃ w : range ρ, Joined (⟨1,1,map_one ρ⟩ : range ρ) w ∧ w.val x = y := by
  obtain ⟨_,g,rfl⟩ := u
  let R : range ρ → range ρ := fun h => ⟨h.val * ρ g⁻¹,by
    obtain ⟨_,k,rfl⟩ := h
    exact ⟨k * g⁻¹,map_mul ρ _ _⟩⟩
  have continuous : Continuous R :=
    (continuous_subtype_val.mul (continuous_const (y := ρ g⁻¹))).subtype_mk _
  have start : R ⟨_,g,rfl⟩ = ⟨1,1,map_one ρ⟩ :=
    Subtype.ext (by change ρ g * ρ g⁻¹ = 1; rw [← map_mul,mul_inv_cancel,map_one])
  refine ⟨R v,start ▸ (p.symm.trans q).map continuous,?_⟩
  have h : ρ g⁻¹ x = z := by
    rw [← hx]
    change (ρ g⁻¹ * ρ g) z = z
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  exact (congrArg v.val h).trans hy

abbrev V₂ := Coord 2 → ℝ

/-- Product of two pure Bloch vectors, expressed in pair coordinates. -/
def PureProduct (z : Pair 2) : Prop :=
  ∃ x y : V₂, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ z = (x,y,vecMulVec x y)

theorem pure_span : Submodule.span ℝ {z | PureProduct z} = ⊤ := by
  let W := Submodule.span ℝ {z | PureProduct z}
  have mem (x y : V₂) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
      (x,y,vecMulVec x y) ∈ W := Submodule.subset_span ⟨x,y,hx,hy,rfl⟩
  have he (i) : unitAxis i ⬝ᵥ unitAxis i = 1 := by simp [unitAxis]
  have hn (i) : -unitAxis i ⬝ᵥ (-unitAxis i) = 1 := by
    rw [neg_dotProduct,dotProduct_neg,neg_neg,he]
  have hx (i) : (unitAxis i,0,0) ∈ W := by
    have h := W.smul_mem (2:ℝ)⁻¹ (W.add_mem (mem _ _ (he i) (he i)) (mem _ _ (he i) (hn i)))
    convert h using 1
    ext <;> simp
    ring
  have hy (j) : (0,unitAxis j,0) ∈ W := by
    have h := W.smul_mem (2:ℝ)⁻¹ (W.add_mem (mem _ _ (he j) (he j)) (mem _ _ (hn j) (he j)))
    convert h using 1
    ext <;> simp
    ring
  apply axes_span W hx hy
  intro i j
  simpa using W.sub_mem (W.sub_mem (mem _ _ (he i) (he j)) (hx i)) (hy j)

/-- One set, chosen independently of the motion and the endpoints. -/
theorem probes : ∃ Q : Finset (Pair 2), Q.card = 15 ∧
    (∀ z ∈ Q, PureProduct z) ∧ Submodule.span ℝ (Q : Set (Pair 2)) = ⊤ := by
  obtain ⟨Q,hQ,nQ,sQ,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ {z | PureProduct z}
  refine ⟨Q,?_,fun _ h => hQ h,sQ.trans pure_span⟩
  rw [pure_span,finrank_top] at nQ
  rw [nQ]
  norm_num [Pair,Coord,Module.finrank_prod,Module.finrank_matrix,
    Module.finrank_fintype_fun_eq_card,Module.finrank_self]

variable {P : Set (Pair 2)} {D : Changes}
local notation "𝓔" => Pair 2 ≃ᵃ[ℝ] Pair 2

/-- Pointwise paths of the displayed actions, tested only on Q. -/
def ProbePaths (P : Set (Pair 2)) (D : Changes) (Q : Set (Pair 2)) : Prop :=
  ∀ x ∈ P.extremePoints ℝ, ∀ y ∈ P.extremePoints ℝ,
    ∃ f : unitInterval → 𝓔, f 0 = 1 ∧ (∀ t, f t ∈ D) ∧
      (∀ z ∈ Q, Continuous fun t => f t z) ∧ f 1 x = y

theorem realize {x y : Pair 2} {G : Type*} [Group G]
    (ρ : G →* (Pair 2 →L[ℝ] Pair 2))
    (available : ∀ g, (PureReachability.equiv ρ ⟨ρ g,g,rfl⟩).toAffineEquiv ∈ D)
    (u : range ρ) (p : Path (⟨1,⟨1,map_one ρ⟩⟩ : range ρ) u) (eq : u.val x = y) :
    ∃ f : unitInterval → 𝓔, f 0 = 1 ∧ (∀ t, f t ∈ D) ∧
      (∀ z : Pair 2, Continuous fun t => f t z) ∧ f 1 x = y := by
  let f := fun t => (PureReachability.equiv ρ (p t)).toAffineEquiv
  refine ⟨f,?_,?_,?_,?_⟩
  · unfold f
    rw [p.source]
    exact AffineEquiv.ext (fun _ => rfl)
  · intro t
    have h (v : range ρ) : (PureReachability.equiv ρ v).toAffineEquiv ∈ D := by
      obtain ⟨_,g,rfl⟩ := v
      exact available g
    exact h _
  · intro z
    exact (continuous_subtype_val.comp p.continuous).clm_apply (continuous_const (y := z))
  · unfold f
    rw [p.target]
    exact eq

/-- The inverse passage needs only that linear parts give the actions.
The path takes values in the image throughout. -/
theorem lift {Q : Set (Pair 2)} (sp : Submodule.span ℝ Q = ⊤)
    (acts : ∀ g : D, ∀ z, linear D g z = g.val z)
    (f : unitInterval → 𝓔) (start : f 0 = 1) (mem : ∀ t, f t ∈ D)
    (c : ∀ z ∈ Q, Continuous fun t => f t z) :
    ∃ u : range (linear D), ∃ q : Path (⟨1,⟨1,map_one (linear D)⟩⟩ : range (linear D)) u,
      ∀ t z, (q t).val z = f t z := by
  let k (t) : D := ⟨f t,mem t⟩
  let v (t) : range (linear D) := ⟨_,mem_range_self (k t)⟩
  have ac (t z) : linear D (k t) z = f t z := acts (k t) z
  have cv : Continuous (fun t => linear D (k t)) :=
    (operator_iff sp _).mpr fun z hz => (c z hz).congr (fun t => (ac t z).symm)
  have src : v 0 = ⟨1,⟨1,map_one (linear D)⟩⟩ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    exact (ac _ _).trans (by rw [start]; rfl)
  exact ⟨v 1,⟨⟨v,cv.subtype_mk _⟩,src,rfl⟩,ac⟩

theorem probe_iff {Q : Set (Pair 2)} (inside : Q ⊆ P) (sp : Submodule.span ℝ Q = ⊤)
    (acts : ∀ g : D, ∀ z, linear D g z = g.val z) :
    ProbePaths P D Q ↔ QuantumLinks.PairPaths P D := by
  constructor
  · intro paths x hx y hy
    obtain ⟨f,src,mem,c,tgt⟩ := paths x hx y hy
    obtain ⟨u,q,h⟩ := lift sp acts f src mem c
    refine ⟨f,src,mem,?_,tgt⟩
    intro z _
    simp_rw [← h]
    exact (continuous_subtype_val.comp q.continuous).clm_apply continuous_const
  · intro paths x hx y hy
    obtain ⟨f,src,mem,c,tgt⟩ := paths x hx y hy
    exact ⟨f,src,mem,fun z hz => c z (inside hz),tgt⟩

theorem finite_paths (hp : Products P) (acts : ∀ g : D, ∀ z, linear D g z = g.val z) :
    ∃ Q : Finset (Pair 2), Q.card = 15 ∧ (∀ z ∈ Q, PureProduct z) ∧
      (ProbePaths P D Q ↔ QuantumLinks.PairPaths P D) := by
  obtain ⟨Q,nq,pq,sq⟩ := probes
  refine ⟨Q,nq,pq,probe_iff ?_ sq acts⟩
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := pq z hz
  exact hp x hx.le y hy.le

end
end Theory.PairOperators
