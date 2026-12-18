import math.IdlePorts
import math.LiftedInverses

/-!
# Joint implementation is a representation

If a linear table separates points, transformations specified on all
table entries compose uniquely. A group of such transformations
therefore lands in the units of the allowed monoid, even when the
monoid has other, noninvertible elements.
-/
namespace Theory.LocalTableActions
open StateCount PairTables ManyTables Products Set
open scoped TensorProduct
noncomputable section

/-- No choice of implementer can change the resulting action. -/
theorem representation {G V W : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (M : Submonoid (Module.End ℝ W))
    (read : W →ₗ[ℝ] V) (inj : Function.Injective read) (σ : G →* Module.End ℝ V)
    (implement : ∀ g, ∃ f ∈ M, ∀ z, read (f z) = σ g (read z)) :
    ∃! π : G →* Mˣ, ∀ g z, read ((π g).val.val z) = σ g (read z) := by
  choose f hf eq using implement
  let act : G →* M := {
    toFun := fun g => ⟨f g,hf g⟩
    map_one' := by
      refine Subtype.ext (LinearMap.ext fun z => inj ?_)
      change read (f 1 z) = read z
      rw [eq,map_one]
      rfl
    map_mul' := by
      intro a b
      refine Subtype.ext (LinearMap.ext fun z => inj ?_)
      change read (f (a*b) z) = read (f a (f b z))
      rw [eq,eq,eq,map_mul]
      rfl }
  refine ⟨act.toHomUnits,eq,fun π h => MonoidHom.ext fun g => ?_⟩
  refine Units.ext (Subtype.ext (LinearMap.ext fun z => inj ?_))
  exact (h g z).trans (eq g z).symm

variable {F : ℕ → System} (T : Tables F) (O : QuantumTheory.Family F)
  {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group G]
  {S : Set V} (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
  (ρ : G →* (V →L[ℝ] V))

local notation "X" => StateCount.System.Space (F 2)

def tensorAction : G × G →* Module.End ℝ (X ⊗[ℝ] X) where
  toFun p := TensorProduct.map (liftChange C hi ρ p.1) (liftChange C hi ρ p.2)
  map_one' := by
    simp only [Prod.fst_one,Prod.snd_one,lift_one,TensorProduct.map_one]
  map_mul' p q := by
    rw [Prod.fst_mul,Prod.snd_mul,lift_mul,lift_mul,TensorProduct.map_mul]

/-- The whole product group is implemented coherently on the one pair.
In particular the inverse comes from the two local inverses. -/
theorem reversible_pair (first : First T O) (right : RightIdle T O)
    (bit : ∀ g, liftChange C hi ρ g ∈ (O 2).changes) :
    ∃! π : G × G →* (O 4).changesˣ, ∀ g h z, table T ((π (g,h)).val.val z) =
      TensorProduct.map (liftChange C hi ρ g) (liftChange C hi ρ h) (table T z) := by
  obtain ⟨π,hπ,only⟩ := representation (O 4).changes (table T)
    (System.injective _ (lastTable T 0).separates) (tensorAction C hi ρ)
    (fun p : G × G => joint T O first right (bit p.1) (bit p.2))
  exact ⟨π,fun g h => hπ (g,h),fun τ ht => only τ fun p => ht p.1 p.2⟩

/-- Each local action can be recovered from the joint action by inserting
the unit-weight origin in the spectator slot. -/
theorem recover (π : G × G →* (O 4).changesˣ)
    (eq : ∀ g h z, table T ((π (g,h)).val.val z) =
      TensorProduct.map (liftChange C hi ρ g) (liftChange C hi ρ h) (table T z))
    (a b c d : G) :
    π (a,b) = π (c,d) ↔ ρ a = ρ c ∧ ρ b = ρ d := by
  let E := bitEquiv C hi
  let w := (LinearMap.fst ℝ ℝ V) ∘ₗ E.toLinearMap
  let u := E.symm (1,0)
  have wt (g) : w (liftChange C hi ρ g u) = 1 := by
    change (bitEquiv C hi (liftChange C hi ρ g u)).1 = 1
    rw [lift_eval]
    exact congrArg Prod.fst (E.apply_symm_apply (1,0))
  have detect {g h : G} (he : ∀ x, liftChange C hi ρ g x = liftChange C hi ρ h x) :
      ρ g = ρ h := by
    ext v
    have e := congrArg (bitEquiv C hi) (he (E.symm (1,v)))
    rw [lift_eval,lift_eval,show bitEquiv C hi (E.symm (1,v)) = (1,v)
      from E.apply_symm_apply _] at e
    exact congrArg Prod.snd e
  constructor
  · intro e
    have same (x y : X) : liftChange C hi ρ a x ⊗ₜ[ℝ] liftChange C hi ρ b y =
        liftChange C hi ρ c x ⊗ₜ[ℝ] liftChange C hi ρ d y := by
      obtain ⟨z,hz⟩ := (lastTable T 0).onto (x ⊗ₜ[ℝ] y)
      have h := (eq a b z).symm.trans ((congrArg (fun t : (O 4).changesˣ =>
        table T (t.val.val z)) e).trans (eq c d z))
      change table T z = _ at hz
      rwa [hz,TensorProduct.map_tmul,TensorProduct.map_tmul] at h
    constructor
    · apply detect
      intro x
      have t := congrArg (fun p : X ⊗[ℝ] X => slice (TensorProduct.comm ℝ X X p) w) (same x u)
      simpa only [TensorProduct.comm_tmul,slice_product,wt,one_smul] using t
    · apply detect
      intro x
      have t := congrArg (fun p : X ⊗[ℝ] X => slice p w) (same u x)
      simpa only [slice_product,wt,one_smul] using t
  · rintro ⟨first,last⟩
    apply Units.ext
    apply Subtype.ext
    refine unique T (eq a b) (fun z => ?_)
    rw [eq]
    unfold liftChange
    rw [first,last]
end
end Theory.LocalTableActions
