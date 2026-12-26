import Mathlib
import math.Irreducible

/-!
# Transport from local crossing rules

A local rule assigns a group element to a path in one open set by
comparing its two endpoints. Locally constant changes of coordinates
give a covering with discrete fiber. Its monodromy extends the rule to
arbitrary paths and proves invariance under endpoint-fixed homotopy.
-/

namespace Theory.CrossingTransport

open Set Topology Filter Path.Homotopic
open scoped unitInterval
noncomputable section

variable {X J G : Type*} [TopologicalSpace X] [Group G]

structure Rule (X J G : Type*) [TopologicalSpace X] [Group G] where
  patch : J → Set X
  isOpen : ∀ i, IsOpen (patch i)
  atPoint : X → J
  mem : ∀ x, x ∈ patch (atPoint x)
  toCenter : J → X → G
  unit : ∀ x, toCenter (atPoint x) x = 1
  agree : ∀ i j, ∀ x ∈ patch i ∩ patch j, ∀ᶠ y in 𝓝 x,
    toCenter j y * (toCenter i y)⁻¹ = toCenter j x * (toCenter i x)⁻¹

namespace Rule

variable (R : Rule X J G) {x y z : X}

/-- A property of homotopy classes local on the open cover and closed
under concatenation holds on all paths. -/
theorem induction_path (P : ∀ {x y : X}, Path.Homotopic.Quotient x y → Prop)
    (piece : ∀ {x y : X} (p : Path x y) (i : J), (∀ t, p t ∈ R.patch i) → P (Path.Homotopic.Quotient.mk p))
    (join : ∀ {x y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
      P p → P q → P (p.trans q)) (q : Path.Homotopic.Quotient x y) : P q := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨t, ht, hm, ⟨N, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (R.isOpen i).preimage p.continuous)
      (fun r _ => mem_iUnion_of_mem (R.atPoint (p r)) (R.mem (p r)))
    have chain (m : ℕ) : P (Path.Homotopic.Quotient.mk (p.subpath (t 0) (t m))) := by
      induction m with
      | zero =>
        rw [Path.subpath_self]
        exact piece _ _ fun _ => R.mem _
      | succ m ih =>
        obtain ⟨i,hi⟩ := hsub m
        have e : Path.Homotopic.Quotient.mk (p.subpath (t 0) (t (m+1))) =
            Path.Homotopic.Quotient.mk ((p.subpath (t 0) (t m)).trans (p.subpath (t m) (t (m+1)))) :=
          Path.Homotopic.Quotient.eq.mpr ⟨(Path.Homotopy.subpathTransSubpath _ _ _ _).symm⟩
        rw [e, Path.Homotopic.Quotient.mk_trans]
        apply join _ _ ih
        apply piece _ i
        intro s
        have h : p.subpath (t m) (t (m+1)) s ∈ range (p.subpath (t m) (t (m+1))) := ⟨s,rfl⟩
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ m))] at h
        obtain ⟨b,hb,e⟩ := h
        rw [← e]
        exact hi hb
    have h := chain N
    rw [ht, hn N le_rfl, Path.subpath_zero_one] at h
    have cast {a b a' b' : X} (p : Path a b) (ha : a' = a) (hb : b' = b)
        (hp : P (Path.Homotopic.Quotient.mk p)) : P (Path.Homotopic.Quotient.mk (p.cast ha hb)) := by
      subst a' b'
      exact hp
    exact cast _ p.source.symm p.target.symm h

local instance (priority := low) fiberTopology : TopologicalSpace G := ⊥
local instance fiberDiscrete : DiscreteTopology G := discreteTopology_bot G

private def bundle : FiberBundleCore J X G where
  baseSet := R.patch
  isOpen_baseSet := R.isOpen
  indexAt := R.atPoint
  mem_baseSet_at := R.mem
  coordChange i j x g := R.toCenter j x * (R.toCenter i x)⁻¹ * g
  coordChange_self := by intros; simp
  coordChange_comp := by intros; group
  continuousOn_coordChange := by
    intro i j p hp
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr (continuousAt_const (y :=
      R.toCenter j p.1 * (R.toCenter i p.1)⁻¹ * p.2))
    have h : ∀ᶠ g in 𝓝 p.2, g = p.2 := by rw [nhds_discrete]; simp
    filter_upwards [continuous_fst.continuousAt.eventually (R.agree i j p.1 hp.1),
      continuous_snd.continuousAt.eventually h] with q hq eq
    simp only [hq, eq]

private theorem cov : IsCoveringMap R.bundle.proj :=
  FiberBundle.isCoveringMap (F := G) (E := R.bundle.Fiber)

private def move (q : Path.Homotopic.Quotient x y) (g : G) : G :=
  (R.cov.monodromy q ⟨⟨x,g⟩,rfl⟩).val.snd

private theorem move_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) (g : G) :
    R.move (p.trans q) g = R.move q (R.move p g) := by
  unfold move
  rw [IsCoveringMap.monodromy_trans_apply]
  generalize R.cov.monodromy p _ = v
  obtain ⟨⟨w,h⟩,hw⟩ := v
  change w = y at hw
  subst w
  rfl

private theorem move_piece (p : Path x y) (i : J) (hp : ∀ t, p t ∈ R.patch i) (g : G) :
    R.move (Path.Homotopic.Quotient.mk p) g = (R.toCenter i y)⁻¹ * (R.toCenter i x * g) := by
  let v := R.toCenter i x * g
  let l : X → R.bundle.TotalSpace := fun a =>
    (R.bundle.localTriv i).toOpenPartialHomeomorph.symm (a,v)
  have e (a : X) : l a = ⟨a, (R.toCenter i a)⁻¹ * v⟩ := by
    unfold l
    rw [FiberBundleCore.localTriv_symm_apply]
    change (⟨a, R.toCenter (R.atPoint a) a * (R.toCenter i a)⁻¹ * v⟩ : R.bundle.TotalSpace) = _
    rw [R.unit, one_mul]
  let q : Path (⟨x,g⟩ : R.bundle.TotalSpace) ⟨y,(R.toCenter i y)⁻¹ * v⟩ :=
    { toFun := l ∘ p
      continuous_toFun := (R.bundle.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
        (p.continuous.prodMk (continuous_const (y := v))) (fun t => ⟨hp t, trivial⟩)
      source' := by simp [e, v]
      target' := by simp [e] }
  have eq : (Path.Homotopic.Quotient.mk q).map ⟨R.bundle.proj,R.cov.continuous⟩ = Path.Homotopic.Quotient.mk p := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have h := R.cov.monodromy_map (Path.Homotopic.Quotient.mk q)
  rw [eq] at h
  exact congrArg (fun a => a.val.snd) h

/-- Homotopy-invariant path weight with later factors on the left. -/
def weight (p : Path.Homotopic.Quotient x y) : G := R.move p 1

theorem weight_piece (p : Path x y) (i : J) (hp : ∀ t, p t ∈ R.patch i) :
    R.weight (Path.Homotopic.Quotient.mk p) = (R.toCenter i y)⁻¹ * R.toCenter i x := by
  rw [weight, move_piece R p i hp, mul_one]

private theorem move_mul (p : Path.Homotopic.Quotient x y) (g : G) : R.move p g = R.weight p * g := by
  refine R.induction_path (fun {_ _} p => ∀ g, R.move p g = R.weight p * g) ?_ ?_ p g
  · intro x y p i hp g
    rw [R.move_piece _ i hp, R.weight_piece _ i hp, mul_assoc]
  · intro x y z p q hp hq g
    simp only [weight] at hp hq ⊢
    rw [move_trans, move_trans, hq, hp, hq (R.move p 1), mul_assoc]

theorem weight_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    R.weight (p.trans q) = R.weight q * R.weight p := by
  rw [weight, move_trans, move_mul R q]
  rfl

end Rule
end
end Theory.CrossingTransport
