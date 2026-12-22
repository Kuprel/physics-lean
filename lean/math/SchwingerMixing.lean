import math.SchwingerSpatial
import math.SchwingerPositive
import math.SchwingerCluster
import math.SchwingerSeparation

/-!
# Spatial clustering in the ordered-test Hilbert space

Apply Euclidean clustering in the spatial direction after reflecting the
left joint test. Inserting the empty test identifies the two limits.
Unitarity gives a uniform bound for extending weak convergence from
the total set of test vectors to the whole Hilbert space.
-/
namespace Theory.SchwingerMixing
open Filter Topology
open BulkDistribution (Plane)

open SchwingerGrowth (Points Joint)
open SchwingerBlocks (pair)

open SchwingerShift (source)
open SchwingerSpace (Index)

open scoped InnerProductSpace
noncomputable section
variable {k l : ℕ} {t : ℝ}

section WeakLimit
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem from_total {a : J → E} (d : CyclicIsometry.Total a) (w : ℝ → E) (v : E) (C : ℝ)
    (b : ∀ s, ‖w s‖ ≤ C)
    (h : ∀ i, Tendsto (fun s => ⟪a i,w s⟫_ℂ) atTop (𝓝 ⟪a i,v⟫_ℂ)) (x : E) :
    Tendsto (fun s => ⟪x,w s⟫_ℂ) atTop (𝓝 ⟪x,v⟫_ℂ) := by
  let S : Submodule ℂ E :=
    { carrier := {y | Tendsto (fun s => ⟪y,w s⟫_ℂ) atTop (𝓝 ⟪y,v⟫_ℂ)}
      zero_mem' := by simp
      add_mem' := by
        intro y z hy hz
        simp only [Set.mem_ofPred_eq,inner_add_left]
        exact Tendsto.add hy hz
      smul_mem' := by
        intro c y hy
        simp only [Set.mem_ofPred_eq,inner_smul_left]
        exact Tendsto.const_mul _ hy }
  have p : IsClosed (S : Set E) := by
    apply IsSeqClosed.isClosed
    intro u y hu hy
    have g := (tendsto_const_nhds (x := y)).sub hy
    have m := g.norm.mul_const C
    rw [sub_self,norm_zero,zero_mul] at m
    have n := hy.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
    refine Metric.tendsto_nhds.mpr fun ε p => ?_
    obtain ⟨i,f,j⟩ := ((m.eventually (gt_mem_nhds (half_pos (half_pos p)))).and
      (Metric.tendsto_nhds.mp n _ (half_pos p))).exists
    have z : Tendsto (fun s => ⟪u i,w s⟫_ℂ) atTop (𝓝 ⟪u i,v⟫_ℂ) := hu i
    filter_upwards [Metric.tendsto_nhds.mp z _ (half_pos (half_pos p))] with s k
    have r : dist ⟪y,w s⟫_ℂ ⟪u i,w s⟫_ℂ < ε/2/2 := by
      rw [dist_eq_norm,← inner_sub_left]
      exact ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (b s) (norm_nonneg _))).trans_lt f
    exact (dist_triangle _ _ _).trans_lt (add_halves ε ▸ add_lt_add
      ((dist_triangle _ _ _).trans_lt ((add_lt_add r k).trans_eq (add_halves _))) j)
  change x ∈ S
  rw [CyclicIsometry.full d p h]
  exact Submodule.mem_top

end WeakLimit

section Extend
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def Mix (V : Stone.Flow E) (o x y : E) :=
  Tendsto (fun s => ⟪x,V.U s y⟫_ℂ) atTop (𝓝 (⟪x,o⟫_ℂ * ⟪o,y⟫_ℂ))
omit [CompleteSpace E] in
theorem reverse (V : Stone.Flow E) (o x y : E) :
    Mix V o x y ↔ Tendsto (fun s => ⟪y,V.U (-s) x⟫_ℂ) atTop (𝓝 ⟪y,⟪o,x⟫_ℂ • o⟫_ℂ) := by
  unfold Mix
  rw [inner_smul_right]
  constructor
  · intro a
    have e := (Complex.continuous_conj.tendsto _).comp a
    simpa only [Function.comp_def,map_mul,inner_conj_symm,Stone.move V x y] using e
  · intro a
    have e := (Complex.continuous_conj.tendsto _).comp a
    simpa only [Function.comp_def,map_mul,inner_conj_symm,Stone.move V x y] using e

theorem extend {a : J → E} (d : CyclicIsometry.Total a)
    (V : Stone.Flow E) (o : E) (p : ∀ i j, Mix V o (a i) (a j)) (x y : E) : Mix V o x y := by
  have h (i) : Mix V o x (a i) := by
    have u := from_total d (fun s => V.U s (a i)) (⟪o,a i⟫_ℂ • o) ‖a i‖
      (fun s => ((V.U s).norm_map _).le) (fun j => by
        rw [inner_smul_right,mul_comm]
        exact p j i) x
    rw [inner_smul_right,mul_comm] at u
    exact u
  exact (reverse V o x y).mpr (from_total d (fun s => V.U (-s) x) _ ‖x‖
    (fun s => ((V.U (-s)).norm_map _).le) (fun i => (reverse V o x (a i)).mp (h i)) y)

end Extend

def exchange : GreenLimit.Rotation := LinearIsometryEquiv.withLpProdComm 2 ℝ ℝ ℝ

def reflect (P : Joint k) : Joint k :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.piCongrRight (fun _ : Fin k => PlaneReflection.θ)) P

section Factor
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem factor {a : J → E} (d : CyclicIsometry.Total a) (V : Stone.Flow E)
    (o : J) (n : ‖a o‖ = 1) (p : ∀ r, V.U r (a o) = a o)
    (A B : J → ℂ) (h : ∀ i j, Tendsto (fun s => ⟪a i,V.U s (a j)⟫_ℂ)
      atTop (𝓝 (A i * B j))) (x y : E) : Mix V (a o) x y := by
  have l (i) : ⟪a i,a o⟫_ℂ = A i * B o := by
    have e := h i o
    simp_rw [p] at e
    exact tendsto_nhds_unique tendsto_const_nhds e
  have r (j) : ⟪a o,a j⟫_ℂ = A o * B j := by
    have e := h o j
    simp_rw [Stone.move V (a o),p] at e
    exact tendsto_nhds_unique tendsto_const_nhds e
  have u : A o * B o = 1 := by rw [← l,inner_self_eq_norm_sq_to_K,n]; simp
  refine extend d V (a o) ?_ x y
  intro i j
  unfold Mix
  rw [l,r,show A i * B o * (A o * B j) = A o * B o * (A i * B j) by ring,u,one_mul]
  exact h i j
omit [CompleteSpace E] in
theorem fixed_ray (V : Stone.Flow E) (o : E) (h : ∀ x y, Mix V o x y)
    (x : E) (e : ∀ r, V.U r x = x) : x = ⟪o,x⟫_ℂ • o := by
  apply ext_inner_left ℂ
  intro y
  have p := h y x
  unfold Mix at p
  simp_rw [e] at p
  rw [inner_smul_right,mul_comm]
  exact tendsto_nhds_unique tendsto_const_nhds p

end Factor

theorem both_ends {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T V : Stone.Flow E) (o : E) (f : ∀ t, T.U t o = o) (h : ∀ x y, Mix V o x y)
    (x y : E) (t : ℝ) :
    Tendsto (fun r => ⟪x,T.U t (V.U r y)⟫_ℂ) atTop (𝓝 (⟪x,o⟫_ℂ * ⟪o,y⟫_ℂ)) ∧
    Tendsto (fun r => ⟪x,T.U t (V.U r y)⟫_ℂ) atBot (𝓝 (⟪x,o⟫_ℂ * ⟪o,y⟫_ℂ)) := by
  simp_rw [Stone.move T x _ t]
  have e : ⟪T.U (-t) x,o⟫_ℂ = ⟪x,o⟫_ℂ := by rw [← Stone.move,f]
  have a := h (T.U (-t) x) y
  unfold Mix at a
  rw [e] at a
  refine ⟨a,?_⟩
  have p := ((reverse V o y (T.U (-t) x)).mp (h _ _)).comp
    (tendsto_neg_atBot_atTop (G := ℝ))
  simpa only [Function.comp_def,neg_neg,inner_smul_right,e,mul_comm] using p

end
end Theory.SchwingerMixing
