import CheckRectangle
import CheckQuarter

/-!
# An open slab and a torus of double temporal length

The boundary-weighted slab action is a sum of one-step actions.
Restrict the Haar product law to the independent variables appearing
in that sum. The kernel with no insertion is a power of the one-step
kernel, up to a change of variables at its far boundary.

The change of variables disappears on gluing. Thus the doubled
partition integral in the correlation bound is exactly the Wilson
integral on the rectangle of twice the time length.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology YangMills
noncomputable section

namespace Rectangle
open WilsonBootstrap WilsonChain WilsonPurity ComplexConjugate
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
open Mirror
variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

def edgeWeight (L k : ℕ) : ℝ :=
  if k = 0 ∨ k = L then 1/2 else if k < L then 1 else 0

theorem edgeWeight_split (a : 0 < L) (k : ℕ) :
    edgeWeight L k = ((if k < L then (1:ℝ) else 0) +
      (if 0 < k ∧ k ≤ L then 1 else 0))/2 := by
  unfold edgeWeight
  split_ifs <;> first | omega | norm_num

theorem next_interior (h : l.val = 4*L) (k : Fin l.val) :
    (0 < (WilsonChain.next k).val ∧ (WilsonChain.next k).val ≤ L) ↔ k.val < L := by
  have a := quarter_pos h
  change 0 < (k.val+1)%l.val ∧ (k.val+1)%l.val ≤ L ↔ _
  by_cases b : k.val + 1 < l.val
  · rw [Nat.mod_eq_of_lt b]
    omega
  rw [show k.val + 1 = l.val by omega,Nat.mod_self]
  omega

theorem edge_sum (h : l.val = 4*L) (R : Fin l.val → ℝ) :
    ∑ k, edgeWeight L k.val * R k = ∑ k, if k.val < L then
      (R k + R (WilsonChain.next k))/2 else 0 := by
  have r := Equiv.sum_comp (finRotate l.val)
    (fun k => if 0 < k.val ∧ k.val ≤ L then R k else 0)
  simp only [← rotate,next_interior h] at r
  have e (k : Fin l.val) : edgeWeight L k.val * R k =
      ((if k.val < L then R k else 0) +
      (if 0 < k.val ∧ k.val ≤ L then R k else 0))/2 := by
    rw [edgeWeight_split (quarter_pos h)]
    split_ifs <;> ring
  simp only [e,← Finset.sum_div,Finset.sum_add_distrib,← r]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp

abbrev Row (g : GaugeGroup) (l : ℕ+) := Fin l.val → Configuration g l
abbrev Section (l : ℕ+) := CrossSection (cube l) timeAxis
abbrev Center (l : ℕ+) := Plane (cube l) timeAxis
abbrev liftAt {l : ℕ+} (p : Center l) (k : Fin l.val) : Site l :=
  extend (cube l) p k
abbrev build (F W : Row g l) : Configuration g l :=
  put (g := g) (x := cube l) (cube l) timeAxis (F,W)

theorem lift_height (p : Center l) (k : Fin l.val) : height (liftAt p k) = k.val :=
  congrArg Fin.val (level_extend (cube l) p k)

set_option backward.isDefEq.respectTransparency false in
theorem weighted (F W : Row g l) (L : ℕ) (k : Fin l.val) :
    (∑ z : Section l, fraction L (liftAt z.1 k,z.2) * cost (build F W) (liftAt z.1 k,z.2)) =
    (if k.val < L then crossing (x := cube l) timeAxis (F k) (F (WilsonChain.next k)) (W k) else 0) +
      edgeWeight L k.val * residual (x := cube l) timeAxis (F k) := by
  let b := SameBase.self timeAxis (cube l)
  unfold crossing residual
  rw [Finset.mul_sum,Finset.ite_sum_zero,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨p,⟨⟨j,a⟩,d⟩⟩ _
  change j < a at d
  have u := lower_spatial d
  change share L a (height (liftAt p k)) * (1 - traceFace (x := cube l)
    (build F W) (liftAt p k) j a) = _
  rw [lift_height]
  by_cases v : a = timeAxis
  · subst a
    rw [transverse_face b (F,W) p k u]
    simp only [share,ne_eq,not_true_eq_false,false_and,ite_false,ite_eq_right u,ite_true,or_true,
      mul_zero,add_zero]
    split <;> simp
  rw [parallel_face b (F,W) p k u v]
  simp [share,u,v,edgeWeight]

def within (h : l.val = 4*L) (k : Fin L) : Fin l.val :=
  ⟨k.val,by omega⟩

theorem enumerate (h : l.val = 4*L) (f : Fin l.val → ℝ) :
    (∑ k, if k.val < L then f k else 0) = ∑ k : Fin L, f (within h k) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ => within h k)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.isLt⟩) ?_ ?_ (fun _ _ => rfl)
  · intro j _ k _ e
    exact Fin.ext (congrArg (@Fin.val l.val) e)
  · intro k hk
    exact ⟨⟨k.val,(Finset.mem_filter.mp hk).2⟩,Finset.mem_univ _,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem slab_prices (h : l.val = 4*L) (F W : Row g l) :
    slabEnergy L (build F W) = ∑ k : Fin L, price (x := cube l) timeAxis
      (F (within h k)) (F (WilsonChain.next (within h k))) (W (within h k)) := by
  have s := planes (SameBase.self timeAxis (cube l))
    (fun p => fraction L (l := l) p * cost (build F W) p)
  change slabEnergy L (build F W) =
    ∑ k : Fin l.val, ∑ z : Section l, fraction L (liftAt z.1 k,z.2) *
      cost (build F W) (liftAt z.1 k,z.2) at s
  rw [s]
  simp only [weighted,Finset.sum_add_distrib]
  rw [edge_sum h (fun k => residual (x := cube l) timeAxis (F k)),enumerate h,enumerate h,
    ← Finset.sum_add_distrib]
  rfl

abbrev originAt {l : ℕ+} (p : Site l) : Site l :=
  (base (cube l) (y := cube l) timeAxis p).val

theorem recover (p : Site l) : originAt p + jump l (height p) = p := by
  funext i
  change (if i = timeAxis then 0 else ((p i).val : ZMod l.val)) +
    (jump l (height p) i : ZMod l.val) = p i
  by_cases a : i = timeAxis
  · subst i
    simp [jump,height]
  simp [jump,a]

theorem from_zero (p : Site l) (e : height p = 0) : originAt p = p := by
  have b := recover p
  rw [e] at b
  simpa [jump] using b

theorem from_end (p : Site l) (e : height p = L) (V : Configuration g l) (j : Axis) :
    advance g l L V (originAt p,j) = V (p,j) := by
  change V (originAt p + jump l L,j) = V (p,j)
  rw [← e,recover]

def endpoints (L : ℕ) (U V : Configuration g l) (F : Row g l) : Row g l := fun k =>
  if k.val = 0 then U else if k.val = L then advance g l L V else F k

abbrev atTime {l : ℕ+} (p : Site l) : Fin l.val := ⟨height p,ZMod.val_lt _⟩

theorem build_apply (F W : Row g l) (p : Site l) (j : Axis) :
    build F W (p,j) = (if j = timeAxis then W else F) (atTime p) (originAt p,j) := rfl

theorem fill_agrees (h : l.val = 4*L) (U V : Configuration g l) (F W : Row g l) :
    EqOn (fill g l L ((U,V),build F W)) (build (endpoints L U V F) W)
      (front l L ∪ walls l L) := by
  rintro ⟨p,j⟩ e
  rw [build_apply]
  by_cases f : (p,j) ∈ front l L
  · change (if (p,j) ∈ front l L then build F W (p,j) else
        if height p = 0 then U (p,j) else V (p,j)) = _
    rw [ite_eq_left f,build_apply]
    by_cases r : j = timeAxis
    · rw [ite_eq_left r,ite_eq_left r]
    have z : 0 < height p := f.2.resolve_right r
    have a : height p < L := f.1
    simp only [ite_eq_right r,endpoints,atTime,ite_eq_right (ne_of_gt z),ite_eq_right (ne_of_lt a)]
  obtain ⟨s,t⟩ := e.resolve_left f
  change j ≠ timeAxis at s
  change height p = 0 ∨ height p = L at t
  rw [ite_eq_right s]
  change (if (p,j) ∈ front l L then build F W (p,j) else
      if height p = 0 then U (p,j) else V (p,j)) = _
  rw [ite_eq_right f]
  rcases t with t|t
  · simp only [endpoints,atTime,ite_eq_left t,from_zero p t]
  · have d : height p ≠ 0 := t.symm ▸ (quarter_pos h).ne'
    simp only [endpoints,atTime,ite_eq_right d,ite_eq_left t,from_end p t]

theorem mix (h : l.val = 4*L) (U V : Configuration g l) (F W : Row g l) :
    slabEnergy L (fill g l L ((U,V),build F W)) =
      slabEnergy L (build (endpoints L U V F) W) :=
  slabEnergy_local h (fill_agrees h U V F W)

theorem subsample {x : Shape} (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {m n : ℕ} (r : Fin m → Fin n) (b : Function.Injective r)
    (f : (Fin m → Field g x) → ℂ) (c : Continuous f) :
    (∫ z, f (z ∘ r) ∂law (haar x ν) n) = ∫ w, f w ∂law (haar x ν) m := by
  let j : (Fin n → Field g x) →* (Fin m → Field g x) :=
    ⟨⟨fun z => z ∘ r,rfl⟩,fun _ _ => rfl⟩
  have u : Continuous j := continuous_pi fun k => continuous_apply (r k)
  have v : Function.Surjective j := by
    intro w
    exact ⟨Function.extend r w 1,Function.extend_comp b w 1⟩
  have := law_haar x ν m
  have := law_haar x ν n
  have p : MeasurePreserving j (law (haar x ν) n) (law (haar x ν) m) :=
    MonoidHom.measurePreserving u v (by rw [measure_univ,measure_univ])
  have e := integral_map (μ := law (haar x ν) n) p.measurable.aemeasurable c.aestronglyMeasurable
  rw [p.map_eq] at e
  exact e.symm

theorem within_injective (h : l.val = 4*L) : Function.Injective (within h) :=
  fun _ _ e => Fin.ext (congrArg (@Fin.val l.val) e)

def inside {n : ℕ} (h : l.val = 4*(n+1)) (k : Fin n) : Fin l.val := within h k.succ

theorem inside_injective {n : ℕ} (h : l.val = 4*(n+1)) : Function.Injective (inside h) :=
  fun _ _ e => Fin.succ_injective _ (within_injective h e)

theorem left_sequence {n : ℕ} (h : l.val = 4*(n+1)) (U V : Configuration g l)
    (F : Row g l) :
    (fun k => endpoints (n+1) U V F (within h k)) =
    Fin.cons (α := fun _ : Fin (n+1) => Configuration g l) U (F ∘ inside h) := by
  funext k
  induction k using Fin.cases with
  | zero => simp [endpoints,within]
  | succ k =>
    have e : k.val+1 ≠ n+1 := by omega
    simp [endpoints,inside,within,e,k.isLt.ne]

theorem within_succ {n : ℕ} (h : l.val = 4*(n+1)) (k : Fin n) :
    WilsonChain.next (within h k.castSucc) = inside h k := by
  apply Fin.ext
  change (k.val+1)%l.val = k.val+1
  exact Nat.mod_eq_of_lt (by omega)

theorem right_sequence {n : ℕ} (h : l.val = 4*(n+1)) (U V : Configuration g l)
    (F : Row g l) :
    (fun k => endpoints (n+1) U V F (WilsonChain.next (within h k))) =
    Fin.snoc (α := fun _ : Fin (n+1) => Configuration g l) (F ∘ inside h) (advance g l (n+1) V) := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    have e : (WilsonChain.next (within h (Fin.last n))).val = n+1 :=
      Nat.mod_eq_of_lt (show n+1 < l.val by omega)
    simp [endpoints,e]
  | cast k =>
    rw [within_succ h]
    simp [endpoints,inside,within,k.isLt.ne]

theorem insert_links (x : Shape) (i : Axis) {n m : ℕ} (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ) (u v : Fin n → Field g x)
    (r : Fin n → Fin m) (e : Function.Injective r) :
    (∫ w, (Real.exp (-β * ∑ k, price i (u k) (v k) (w (r k))) : ℂ) ∂law (haar x ν) m) =
      ∏ k : Fin n, sheet x i ν β (u k,v k) := by
  rw [product_formula]
  let f := fun z : Fin n → Field g x =>
    (Real.exp (-β * ∑ k, price i (u k) (v k) (z k)) : ℂ)
  have c : Continuous f := by
    apply Complex.continuous_ofReal.comp
    apply Continuous.rexp
    refine continuous_const.mul
      (g := fun z : Fin n → Field g x => ∑ k, price i (u k) (v k) (z k)) ?_
    apply continuous_finsetSum
    intro k _
    exact price_cont i continuous_const continuous_const (continuous_apply _)
  exact subsample ν r e f c

set_option backward.isDefEq.respectTransparency false in
theorem inner_path {n : ℕ} (h : l.val = 4*(n+1)) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ) (U V : Configuration g l)
    (F : Row g l) :
    (∫ W, dress (n+1) β 1 (fill g l (n+1) ((U,V),build F W))
      ∂law (haar (cube l) ν) l.val) =
      string (sheet (cube l) timeAxis ν β) U (advance g l (n+1) V) (F ∘ inside h) := by
  rw [string,← left_sequence h U V F,← right_sequence h U V F]
  let a := endpoints (n+1) U V F
  refine Eq.trans ?_ (insert_links (cube l) timeAxis ν β (fun k => a (within h k))
    (fun k => a (WilsonChain.next (within h k))) (within h) (within_injective h))
  refine integral_congr_ae ?_
  filter_upwards with W
  simp only [dress,ContinuousMap.coe_mk,one_apply,mul_one,
    mix h,slab_prices h,a]

theorem arc_power (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) (U V : Configuration g l) :
    arc (l := l) ν L β 1 (U,V) =
      walk (haar (cube l) ν) (sheet (cube l) timeAxis ν β) L (U,advance g l L V) := by
  have a := quarter_pos h
  cases L with
  | zero => omega
  | succ n =>
    let f : Configuration g l → ℂ := fun Z => dress (n+1) β 1 (fill g l (n+1) ((U,V),Z))
    have c : Continuous f := (dress (n+1) β 1).continuous.comp
      ((fill g l (n+1)).continuous.comp (continuous_const.prodMk continuous_id))
    let A := sheet (cube l) timeAxis ν β
    let E := advance g l (n+1) V
    refine (integral_assembly (SameBase.self timeAxis (cube l)) ν f c).trans ?_
    refine Eq.trans ?_ (path_formula (haar (cube l) ν) A n U E)
    refine Eq.trans ?_ (subsample (x := cube l) ν (inside h) (inside_injective h)
      (string A U E) (string_cont A U E))
    exact integral_congr_ae (Eventually.of_forall fun F => inner_path h ν β U V F)

theorem change_last {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (a b : Sheet X) (v : X → X) (m : MeasurePreserving v μ μ)
    (e : ∀ x y, a (x,y) = b (x,v y)) :
    glue μ a a = glue μ b b := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  simp only [glue_apply,e]
  have c : Continuous (fun u => b (x,u) * conj (b (y,u))) := by fun_prop
  have r := integral_map (μ := μ) m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at r
  exact r.symm

theorem arc_twice (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) :
    let A := arc (l := l) ν L β 1
    glue (productLaw l ν) A A =
      walk (haar (cube l) ν) (sheet (cube l) timeAxis ν β) (2*L) := by
  rw [walk_double _ (sheet_adj _ _ _ _) (quarter_pos h)]
  exact change_last (productLaw l ν) _ _ (advance g l L)
    (WilsonResampling.rearrange_haar ν (slide (jump l L))) (arc_power h ν β)

theorem twice_moment (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) :
    doublePartition l ν L β = moment (haar (cube l) ν) (sheet (cube l) timeAxis ν β) l.val := by
  let a := sheet (cube l) timeAxis ν β
  let μ := haar (cube l) ν
  have u : doublePartition l ν L β = fourth μ (walk μ a (2*L)) :=
    congrArg (fourth μ) (arc_twice h ν β)
  have b : 0 < 2*L := Nat.mul_pos (by decide) (quarter_pos h)
  rw [u,fourth,← walk_double μ (show adj a = a from sheet_adj _ _ _ _) b,moment]
  exact congrArg (fun j => squareSize μ (walk μ a j)) (by omega : 2*(2*L) = l.val)

def halfSide (h : l.val = 4*L) : ℕ+ := ⟨2*L, Nat.mul_pos (by decide) (quarter_pos h)⟩

theorem halfSide_eq (h : l.val = 4*L) : 2 * halfSide h = l := by
  apply Subtype.ext
  change 2*(2*L) = l.val
  omega

theorem cube_Z (ν : Measure g.image) (β : ℝ) (q : ℕ+) :
    Z ν β (cube q) = partition (2*q) ν β :=
  Rectangle.square ν β (2*q)

theorem doubled_time (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) :
    Z ν β (up timeAxis (cube (halfSide h))) = doublePartition l ν L β := by
  rw [by_moment (SameBase.up timeAxis (cube (halfSide h))) ν β,twice_moment h ν β]
  have u : both (cube (halfSide h)) = cube l := by
    funext i
    exact halfSide_eq h
  have v : up timeAxis (cube (halfSide h)) timeAxis = l := by
    simp only [WilsonBootstrap.up,cube,ite_true,halfSide_eq h]
  rw [u,v]

theorem shortfall_axial (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) :
    shortfall l ν L β = axial (Z ν β) timeAxis (cube (halfSide h)) := by
  rw [axial,loss,cube_Z,doubled_time h ν β,halfSide_eq h]
  rfl

end Rectangle

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Rectangle.slab_prices
#print axioms WilsonPublicCheck.Rectangle.subsample
#print axioms WilsonPublicCheck.Rectangle.arc_power
#print axioms WilsonPublicCheck.Rectangle.twice_moment
#print axioms WilsonPublicCheck.Rectangle.doubled_time
#print axioms WilsonPublicCheck.Rectangle.shortfall_axial
