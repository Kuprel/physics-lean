import math.SchwingerRefine
import physics.SchwingerDefect

/-!
# Preserving a quantitative connected signal under localization

Keep the excess of the deficit above a fixed multiple of the product
of the four probe masses strictly positive. When a probe is split by
a smooth cutoff one of the two pieces must preserve this inequality.
-/
namespace Theory.SchwingerRefine
open Filter Topology MeasureTheory Metric Finset
open BulkDistribution (Plane Test)
open SmearFourth (Weak)
open SchwingerGrowth (Points tensor)
open SchwingerDefect (connected deficit)
open scoped ContDiff
noncomputable section
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def excess (γ : ℝ) (f : Fin 4 → Test) := -connected ht f - γ * total f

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
end Theory.SchwingerRefine
