import FromAxioms.NullVariation

/-!
# From achronality in a null Fermi chart to nonnegative index

Coordinates are (t,x,z), with t the affine parameter, x in the screen
and z along the complementary null vector. The source sheet is written
in adapted coordinates as t = 0, z = height A x. The metric input is
the continuous extension of the rescaled squared speed under
(x,z) ↦ (εx,ε²z), with its quadratic coefficient on the ray.
Only tangent vectors in a fixed open neighborhood of the ray are used.
-/
namespace FromAxioms.HorizonCuts
open Raychaudhuri Set Filter Topology
noncomputable section

theorem uniform_negative {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : ℝ × T → ℝ} (hc : Continuous f) (hn : ∀ t, f (0,t) < 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t, f (ε,t) < 0 := by
  have h := isClosedMap_fst_of_compactSpace {p : ℝ × T | 0 ≤ f p}
    (isClosed_le continuous_const hc)
  have e : (0:ℝ) ∈ (Prod.fst '' {p : ℝ × T | 0 ≤ f p})ᶜ := by
    rintro ⟨⟨ε,t⟩,ht,rfl⟩
    exact (hn t).not_ge ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.isOpen_compl.mem_nhds e)] with ε hε t
  exact lt_of_not_ge fun ht => hε ⟨(ε,t),ht,rfl⟩

abbrev TangentData := ℝ × ℝ × Transverse × ℝ × Transverse × ℝ

def size (x : Transverse) (z : ℝ) (v : Transverse) (u : ℝ) :=
  ‖x‖ + |z| + ‖v‖ + |u|

structure Tube (K : ℝ → Screen) (L : ℝ) where
  radius : ℝ
  pos : 0 < radius
  speed : ℝ → Transverse → ℝ → Transverse → ℝ → ℝ
  scaled : TangentData → ℝ
  cont : Continuous scaled
  value : ∀ t ∈ Icc 0 L, ∀ x z v u, scaled (t,0,x,z,v,u) = integrand (K t) x v - 2*u
  expansion : ∀ t ∈ Icc 0 L, ∀ (ε : ℝ) x z v u, 0 < ε →
    size (ε • x) (ε^2*z) (ε • v) (ε^2*u) < radius →
    speed t (ε • x) (ε^2*z) (ε • v) (ε^2*u) = ε^2 * scaled (t,ε,x,z,v,u)

namespace Tube
variable {K : ℝ → Screen} {L a b δ : ℝ} (T : Tube K L)

def Timelike (a b : ℝ) (X D : ℝ → Transverse) (Z U : ℝ → ℝ) : Prop :=
  Segment X D a b ∧ (∀ t ∈ Icc a b, HasDerivAt Z (U t) t) ∧ ContinuousOn U (Icc a b) ∧
    ∀ t ∈ Icc a b, size (X t) (Z t) (D t) (U t) < T.radius ∧ T.speed t (X t) (Z t) (D t) (U t) < 0

def Shortcut (A : Screen) : Prop :=
  ∃ s ∈ Ico (0:ℝ) L, ∃ X D Y E : ℝ → Transverse, ∃ Z U W V : ℝ → ℝ,
    T.Timelike 0 s X D Z U ∧ T.Timelike s L Y E W V ∧
    Z 0 = height A (X 0) ∧ X s = Y s ∧ Z s = W s ∧ Y L = 0 ∧ W L = 0

theorem perturb {X D : ℝ → Transverse} {Z U : ℝ → ℝ} (sub : Icc a b ⊆ Icc 0 L)
    (hx : Segment X D a b) (hd : 0 < δ)
    (hz : Lift (fun t => integrand (K t) (X t) (D t)) a b δ Z U) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.Timelike a b (fun t => ε • X t) (fun t => ε • D t)
      (fun t => ε^2 * Z t) (fun t => ε^2 * U t) := by
  have cx : ContinuousOn X (Icc a b) := fun t ht => (hx.1 t ht).continuousAt.continuousWithinAt
  have cz : ContinuousOn Z (Icc a b) := fun t ht => (hz.diff t ht).continuousAt.continuousWithinAt
  let x := (Icc a b).domRestrict X
  let z := (Icc a b).domRestrict Z
  let v := (Icc a b).domRestrict D
  let u := (Icc a b).domRestrict U
  have h₁ : Continuous x := cx.domRestrict
  have h₂ : Continuous z := cz.domRestrict
  have h₃ : Continuous v := hx.2.domRestrict
  have h₄ : Continuous u := hz.cont.domRestrict
  let f (p : ℝ × Icc a b) := T.scaled (p.2.val,p.1,x p.2,z p.2,v p.2,u p.2)
  let g (p : ℝ × Icc a b) := size (p.1 • x p.2) (p.1^2*z p.2) (p.1 • v p.2)
    (p.1^2*u p.2) - T.radius
  have hf : Continuous f := T.cont.comp (f:=fun p : ℝ × Icc a b =>
    (p.2.val,p.1,x p.2,z p.2,v p.2,u p.2)) (by fun_prop)
  have hg : Continuous g := by unfold g size; fun_prop
  have nf (t : Icc a b) : f (0,t) < 0 := by
    rw [show f (0,t) = integrand (K t) (X t) (D t) - 2*U t from
      T.value t (sub t.property) _ _ _ _,hz.speed _ t.property]
    exact neg_neg_of_pos hd
  have ng (t : Icc a b) : g (0,t) < 0 := by simp [g,size,T.pos]
  filter_upwards [uniform_negative hf nf,uniform_negative hg ng,self_mem_nhdsWithin]
    with ε he hr hp
  have heps : 0 < ε := hp
  refine ⟨⟨fun t ht => (hx.1 t ht).const_smul ε,hx.2.const_smul ε⟩,
    fun t ht => (hz.diff t ht).const_mul (ε^2),hz.cont.const_mul _,?_⟩
  intro t ht
  have hs : size (ε • X t) (ε^2*Z t) (ε • D t) (ε^2*U t) < T.radius :=
    sub_neg.mp (hr ⟨t,ht⟩)
  refine ⟨hs,?_⟩
  rw [T.expansion t (sub ht) _ _ _ _ _ heps hs]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos heps) (he ⟨t,ht⟩)

theorem index {A : Screen} (hk : ContinuousOn K (Icc 0 L)) (h : ¬ T.Shortcut A) :
    Minimizing A K L := by
  by_contra bad
  obtain ⟨s,hs,X,D,Y,E,δ,Z,U,W,V,hx,hy,hxy,hyL,hd,hz,hw,h0,hsw,hwL⟩ :=
    negative_index hk bad
  obtain ⟨ε,he,he'⟩ := ((T.perturb (Icc_subset_Icc_right hs.2.le) hx hd hz).and
    (T.perturb (Icc_subset_Icc_left hs.1) hy hd hw)).exists
  apply h
  refine ⟨s,hs,_,_,_,_,_,_,_,_,he,he',?_,by rw [hxy],by rw [hsw],by rw [hyL,smul_zero],
    by rw [hwL,mul_zero]⟩
  rw [h0]
  simp only [height,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring
end Tube
end
end FromAxioms.HorizonCuts
