import FromAxioms.SchwingerDefect

/-!
# Preserving a quantitative connected signal under localization

Keep the excess of the deficit above a fixed multiple of the product
of the four probe masses strictly positive. When a probe is split by
a smooth cutoff one of the two pieces must preserve this inequality.
-/
namespace FromAxioms.SchwingerRefine
open Filter Topology MeasureTheory Metric Finset
open BulkDistribution (Plane Test)
open SmearFourth (Weak)
open SchwingerGrowth (Points tensor)
open SchwingerDefect (connected deficit)
open scoped ContDiff
noncomputable section
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def Smaller (f g : Test) :=
  (∀ z, 0 ≤ g z) ∧ ∀ z, g z ≠ 0 → f z ≠ 0

theorem Smaller.trans {f g h : Test} (a : Smaller f g) (b : Smaller g h) :
    Smaller f h := ⟨b.1,fun z q => a.2 z (b.2 z q)⟩

theorem Smaller.support {f g : Test} (a : Smaller f g) :
    tsupport ⇑g ⊆ tsupport ⇑f := closure_mono fun z => a.2 z

theorem Smaller.compact {f g : Test} (a : Smaller f g) (h : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑g := h.isCompact.of_isClosed_subset (isClosed_tsupport _) a.support

theorem cut (f : Test) (x : Plane) {r : ℝ} (a : 0 < r) (c : HasCompactSupport ⇑f)
    (p : ∀ z, 0 ≤ f z) : ∃ g : Test, Smaller f g ∧ Smaller f (f-g) ∧
      (∀ z, g z ≠ 0 → dist z x < r) ∧ ∀ z, dist z x < r/2 → (f-g) z = 0 := by
  let u : ContDiffBump x.1 := ⟨r/2,r,half_pos a,half_lt_self a⟩
  let v : ContDiffBump x.2 := ⟨r/2,r,half_pos a,half_lt_self a⟩
  let b (z : Plane) := u z.1 * v z.2
  have d : ContDiff ℝ ∞ b := (u.contDiff.comp contDiff_fst).mul (v.contDiff.comp contDiff_snd)
  let g := (c.mul_right (f' := b)).toSchwartzMap ((f.smooth ⊤).mul d)
  have e (z : Plane) : g z = f z * b z := rfl
  have j (z : Plane) : 0 ≤ g z :=
    mul_nonneg (p z) (mul_nonneg u.nonneg v.nonneg)
  have l (z : Plane) : g z ≤ f z :=
    mul_le_of_le_one_right (p z) (mul_le_one₀ u.le_one v.nonneg v.le_one)
  refine ⟨g,⟨j,fun z h q => h (by rw [e,q,zero_mul])⟩,
    ⟨fun z => sub_nonneg.mpr (l z),fun z h q => h (by simp only [sub_apply,e,q,zero_mul,sub_zero])⟩,
    ?_,?_⟩
  · intro z h
    rw [Prod.dist_eq,max_lt_iff]
    have w := right_ne_zero_of_mul (show f z * (u z.1 * v z.2) ≠ 0 from h)
    exact ⟨lt_of_not_ge fun q => w (mul_eq_zero_of_left (u.zero_of_le_dist q) _),
      lt_of_not_ge fun q => w (mul_eq_zero_of_right _ (v.zero_of_le_dist q))⟩
  · intro z h
    rw [Prod.dist_eq,max_lt_iff] at h
    rw [sub_apply,e]
    unfold b
    rw [u.one_of_mem_closedBall (mem_closedBall.mpr h.1.le),
      v.one_of_mem_closedBall (mem_closedBall.mpr h.2.le),one_mul,mul_one,sub_self]

def Narrow (r : ℝ) (f : Test) := ∃ x : Plane, ∀ z, f z ≠ 0 → dist z x < r

theorem focus (Q : Test → ℝ) (u : ∀ g h, Q (g+h) = Q g + Q h)
    (f : Test) (c : HasCompactSupport ⇑f) (p : ∀ z, 0 ≤ f z) (j : 0 < Q f)
    {r : ℝ} (a : 0 < r) : ∃ g : Test, Smaller f g ∧ Narrow r g ∧ 0 < Q g := by
  have cover : tsupport ⇑f ⊆ ⋃ x : Plane, ball x (r/2) := fun z _ =>
    Set.mem_iUnion.mpr ⟨z,mem_ball_self (half_pos a)⟩
  obtain ⟨s,v⟩ := IsCompact.elim_finite_subcover c (fun x => ball x (r/2))
    (fun _ => isOpen_ball) cover
  have b (z) (h : f z ≠ 0) : ∃ x ∈ s, dist z x < r/2 := by
    obtain ⟨x,l⟩ := Set.mem_iUnion.mp (v (subset_tsupport _ h))
    obtain ⟨q,w⟩ := Set.mem_iUnion.mp l
    exact ⟨x,q,mem_ball.mp w⟩
  clear cover v
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have e : f = 0 := by
      ext z
      by_contra n
      obtain ⟨x,h,_⟩ := b z n
      exact notMem_empty x h
    subst f
    have l := u 0 0
    rw [zero_add] at l
    linarith
  | @insert x s _ ih =>
    obtain ⟨g,h,k,m,w⟩ := cut f x a c p
    by_cases q : 0 < Q g
    · exact ⟨g,h,⟨x,m⟩,q⟩
    have rpos : 0 < Q (f-g) := by
      have l := u (f-g) g
      rw [sub_add_cancel] at l
      linarith only [l,j,q]
    have rcover (z) (l : (f-g) z ≠ 0) : ∃ y ∈ s, dist z y < r/2 := by
      obtain ⟨y,t,d⟩ := b z (k.2 _ l)
      rcases mem_insert.mp t with e|e
      · subst y; exact (l (w z d)).elim
      exact ⟨y,e,d⟩
    obtain ⟨i,o,l,e⟩ := ih (f-g) (k.compact c) k.1 rpos rcover
    exact ⟨i,k.trans o,l,e⟩

def mass (g : Test) := ∫ x, g x

def total (f : Fin 4 → Test) := ∏ i, mass (f i)

def excess (γ : ℝ) (f : Fin 4 → Test) := -connected ht f - γ * total f

theorem product_add (f : Fin 4 → Test) (i : Fin 4) (g h : Test)
    (A : Fin 4 → Test → ℝ) (a : A i (g+h) = A i g + A i h) :
    (∏ j, A j (Function.update f i (g+h) j)) =
      (∏ j, A j (Function.update f i g j)) + ∏ j, A j (Function.update f i h j) := by
  have e (w : Test) : (∏ j, A j (Function.update f i w j)) =
      A i w * ∏ j ∈ univ.erase i, A j (f j) := by
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [e,e,e,a,add_mul]

include hs in
theorem additive (γ : ℝ) (f : Fin 4 → Test) (i : Fin 4) (g h : Test) :
    excess ht γ (Function.update f i (g+h)) =
      excess ht γ (Function.update f i g) + excess ht γ (Function.update f i h) := by
  let V (w : Test) := Function.update f i w
  let G (w : Test) := tensor (fun j => ⇑(V w j))
  have e (x : Points 4) : G (g+h) x = G g x + G h x :=
    product_add f i g h (fun j w => w (x j)) rfl
  have u (w : Test) := SchwingerDefect.on_tensor ht hs (V w)
  have j : -connected ht (V (g+h)) = -connected ht (V g) + -connected ht (V h) := by
    refine tendsto_nhds_unique (u _) (((u g).add (u h)).congr fun n => ?_)
    change deficit t n (G g) + deficit t n (G h) = deficit t n (G (g+h))
    simp only [deficit,e,mul_add,add_mul,sum_add_distrib]
  have l : total (V (g+h)) = total (V g) + total (V h) :=
    product_add f i g h (fun _ w => mass w) (integral_add g.integrable h.integrable)
  unfold V at j l
  unfold excess
  rw [j,l,mul_add]
  ring

include hs in
theorem refine_all (γ : ℝ) {r : ℝ} (a : 0 < r) (f : Fin 4 → Test)
    (c : ∀ i, HasCompactSupport ⇑(f i)) (p : ∀ i z, 0 ≤ f i z) (j : 0 < excess ht γ f)
    (S : Finset (Fin 4)) : ∃ g : Fin 4 → Test, (∀ i, Smaller (f i) (g i)) ∧
      (∀ i ∈ S, Narrow r (g i)) ∧ 0 < excess ht γ g := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,fun i => ⟨p i,fun _ => id⟩,by simp,j⟩
  | @insert i S _ ih =>
    obtain ⟨g,h,k,u⟩ := ih
    let Q := fun z => excess ht γ (Function.update g i z)
    have v : 0 < Q (g i) := by simpa only [Q,Function.update_eq_self] using u
    obtain ⟨w,b,q,y⟩ := focus Q (additive ht hs γ g i) (g i) ((h i).compact (c i)) (h i).1 v a
    refine ⟨Function.update g i w,fun l => ?_,fun l hl => ?_,y⟩
    · by_cases e : l = i
      · subst l; rw [Function.update_self]; exact (h i).trans b
      rw [Function.update_of_ne e]
      exact h l
    · by_cases e : l = i
      · subst l; rw [Function.update_self]; exact q
      rw [Function.update_of_ne e]
      exact k l ((mem_insert.mp hl).resolve_left e)

include hs in
theorem active {γ : ℝ} {f : Fin 4 → Test} (a : 0 < excess ht γ f) (i : Fin 4) :
    ∃ z, f i z ≠ 0 := by
  by_contra! e
  have u : f i + f i = f i := by ext z; simp only [add_apply,e,add_zero]
  have h := additive ht hs γ f i (f i) (f i)
  rw [u,Function.update_eq_self] at h
  linarith only [a,h]

theorem mass_pos {g : Test} (k : HasCompactSupport ⇑g) (p : ∀ z, 0 ≤ g z)
    (w : ∃ z, g z ≠ 0) : 0 < mass g := by
  obtain ⟨z,h⟩ := w
  exact g.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero k p (x := z) h

def normalize (f : Fin 4 → Test) (i : Fin 4) : Test := (mass (f i))⁻¹ • f i

theorem normalized {f : Fin 4 → Test} {i : Fin 4} (p : 0 < mass (f i)) :
    (∫ z, normalize f i z) = 1 := by
  simp only [normalize,smul_apply,integral_const_mul,smul_eq_mul]
  exact inv_mul_cancel₀ p.ne'

theorem contained {f : Fin 4 → Test} {i : Fin 4} (u : ∀ z, 0 ≤ f i z) (p : 0 < mass (f i)) :
    Smaller (f i) (normalize f i) := by
  refine ⟨fun z => mul_nonneg (inv_pos.mpr p).le (u z),fun z h q => ?_⟩
  exact h (by simp [normalize,q])

include hs in
theorem rescale (f : Fin 4 → Test) :
    -connected ht (normalize f) = (total f)⁻¹ * -connected ht f := by
  let G (g : Fin 4 → Test) := tensor (fun i => ⇑(g i))
  have e (x : Points 4) : G (normalize f) x = (total f)⁻¹ * G f x := by
    simp only [G,tensor,normalize,smul_apply,smul_eq_mul,prod_mul_distrib,prod_inv_distrib,total]
  refine tendsto_nhds_unique (SchwingerDefect.on_tensor ht hs _)
    (((SchwingerDefect.on_tensor ht hs f).const_mul (total f)⁻¹).congr fun n => ?_)
  change (total f)⁻¹ * deficit t n (G f) = deficit t n (G (normalize f))
  simp only [deficit,e,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

include hs in
theorem pick {γ : ℝ} {f : Fin 4 → Test} (c : ∀ i, HasCompactSupport ⇑(f i))
    (p : ∀ i z, 0 ≤ f i z) (j : 0 < excess ht γ f) {r : ℝ} (a : 0 < r) :
    ∃ y : Points 4, (∀ i, y i ∈ tsupport ⇑(f i)) ∧ ∃ g : Fin 4 → Test,
      (∀ i z, 0 ≤ g i z) ∧ (∀ i, (∫ z, g i z) = 1) ∧
      (∀ i z, g i z ≠ 0 → dist z (y i) < r) ∧ γ < -connected ht g := by
  obtain ⟨u,b,h,l⟩ := refine_all ht hs γ (half_pos a) f c p j univ
  choose y d using active ht hs l
  have m (i) : 0 < mass (u i) :=
    mass_pos ((b i).compact (c i)) (b i).1 ⟨_,d i⟩
  have v : 0 < total u := prod_pos fun i _ => m i
  have q (i) := contained (f := u) (i := i) (b i).1 (m i)
  refine ⟨y,fun i => subset_tsupport _ ((b i).2 _ (d i)),normalize u,
    fun i => (q i).1,fun i => normalized (m i),?_,?_⟩
  · intro i z hz
    obtain ⟨x,e⟩ := h i (mem_univ _)
    refine (dist_triangle z x (y i)).trans_lt ?_
    rw [dist_comm x (y i)]
    exact (add_lt_add (e z ((q i).2 _ hz)) (e _ (d i))).trans_eq (add_halves r)
  · rw [rescale ht hs,lt_inv_mul_iff₀ v,mul_comm]
    exact sub_pos.mp l

theorem threshold {f : Fin 4 → Test} (n : connected ht f < 0) :
    ∃ γ : ℝ, 0 < γ ∧ 0 < excess ht γ f := by
  have v : Continuous (fun γ => excess ht γ f) := by unfold excess; fun_prop
  have h : 0 < excess ht 0 f := by simpa [excess] using n
  obtain ⟨γ,q,p⟩ := ((v.continuousWithinAt (s := Set.Ioi 0)).tendsto.eventually
    (lt_mem_nhds h) |>.and self_mem_nhdsWithin).exists
  exact ⟨γ,p,q⟩

open SchwingerBlocks (δ small dpos)

def Strong (γ : ℝ) (x : Points 4) :=
  ∀ r : ℝ, 0 < r → ∃ g : Fin 4 → Test, (∀ i z, 0 ≤ g i z) ∧
    (∀ i, (∫ z, g i z) = 1) ∧ (∀ i z, g i z ≠ 0 → dist z (x i) < r) ∧
    γ < -connected ht g

include hs in
theorem accumulate {f : Fin 4 → Test} (c : ∀ i, HasCompactSupport ⇑(f i))
    (p : ∀ i z, 0 ≤ f i z) (n : connected ht f < 0) :
    ∃ x : Points 4, (∀ i, x i ∈ tsupport ⇑(f i)) ∧ ∃ γ : ℝ, 0 < γ ∧ Strong ht γ x := by
  obtain ⟨γ,b,j⟩ := threshold ht n
  choose y h g u m e q using fun k => pick ht hs c p j (dpos k)
  have k := isCompact_univ_pi fun i => show IsCompact (tsupport ⇑(f i)) from c i
  obtain ⟨x,w,φ,a,t⟩ := k.tendsto_subseq (x := y) (fun n i _ => h n i)
  refine ⟨x,fun i => w i (Set.mem_univ _),γ,b,fun r v => ?_⟩
  have z := (small.comp a.tendsto_atTop).eventually_lt_const (half_pos v)
  have l := t.eventually (ball_mem_nhds x (half_pos v))
  obtain ⟨s,d,o⟩ := (z.and l).exists
  refine ⟨g (φ s),u _,m _,fun i z hz => ?_,q _⟩
  have r1 : dist z (y (φ s) i) < r/2 := (e _ i z hz).trans d
  have r2 : dist (y (φ s) i) (x i) < r/2 :=
    (dist_le_pi_dist _ _ i).trans_lt (mem_ball.mp o)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add r1 r2).trans_eq (add_halves r))

end
end FromAxioms.SchwingerRefine
