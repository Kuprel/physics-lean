import math.Teleportation

/-!
# Communication bounds for exact or imperfect teleportation

Each classical label selects one completely positive branch followed
by its own recovery channel. Only the sum before recovery is required
to hide the input. No rank-one assumption on the branches, no choice of
shared state and no restriction on the finite receiver size is needed.
-/
namespace Theory.Teleport
noncomputable section
open Matrix Choi QuantumChannels QuantumCode FrameTheory StateAutomorphisms
open scoped ComplexOrder

variable {ι β κ : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Fintype κ]
local notation "M" => Matrix ι ι ℂ

/-- The unnormalized maximally entangled matrix element of the Choi
operator. Dividing by d² gives the entanglement fidelity at I/d. -/
def overlap (L : Choi.Map ι ι) : ℝ := ∑ a, ∑ b, (L (single a b 1) a b).re

theorem overlap_nonneg {L : Choi.Map ι ι} (pos : CP L) : 0 ≤ overlap L := by
  let v (a : ι × ι) : ℂ := if a.1 = a.2 then 1 else 0
  have e := (Complex.nonneg_iff.mp ((choi.mp pos).dotProduct_mulVec_nonneg v)).1
  simpa [overlap,v,dotProduct,mulVec,Fintype.sum_prod_type,matrix,ite_mul,mul_ite,
    Complex.re_sum] using e

theorem overlap_sum {A : κ → Choi.Map ι ι} {B : Choi.Map ι ι}
    (eq : ∀ X, ∑ j, A j X = B X) : ∑ j, overlap (A j) = overlap B := by
  unfold overlap
  simp_rw [← eq,Matrix.sum_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem overlap_scale (L : Choi.Map ι ι) {a : ℂ} (h : ∀ X, L X = a • X) :
    overlap L = (Fintype.card ι : ℝ)^2 * a.re := by
  simp [overlap,h,sq,mul_assoc]

theorem overlap_fixed (L : Choi.Map ι ι) {σ : M} (ht : σ.trace = 1)
    (h : ∀ X, L X = X.trace • σ) : overlap L = 1 := by
  have tr (a b : ι) : (single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
    simpa [Matrix.one_apply,eq_comm] using trace_mul_single (1 : M) a b (1 : ℂ)
  have hi := congrArg Complex.re ht
  simp only [overlap,h,tr,ite_smul,one_smul,zero_smul]
  simp [trace,Complex.re_sum] at hi
  rw [← hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

/-- Even the number of output dimensions of a branch is arbitrary.
All hiding and exactness conditions are tested on density matrices. -/
structure Hidden (send : κ → Choi.Map ι β) (recover : κ → Choi.Map β ι) : Prop where
  positive : ∀ j, CP (send j)
  channel : ∀ j, IsChannel (recover j)
  constant : ∃ σ ∈ densities β, ∀ X ∈ densities ι, ∑ j, send j X = σ

variable {send : κ → Choi.Map ι β} {recover : κ → Choi.Map β ι}

omit [DecidableEq ι] [Fintype κ] in
theorem cascade {L : Choi.Map ι β} {D : Choi.Map β ι} (p : CP L) (q : IsChannel D) :
    CP (D.comp L) := by
  intro r _ X hx
  have eq : amplify (D.comp L) X = amplify D (amplify L X) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rfl
  rw [eq]
  exact q.cp _ _ (p r X hx)

theorem Hidden.average (h : Hidden send recover) :
    ∃ σ ∈ densities β, ∀ X, ∑ j, send j X = X.trace • σ := by
  obtain ⟨σ,hσ,e⟩ := h.constant
  refine ⟨σ,hσ,fun X => by_density (P := fun Y => ∑ j, send j Y = Y.trace • σ) ?_ ?_ ?_ ?_ X⟩
  · simp
  · intro Y Z hy hz
    simp only [map_add,Finset.sum_add_distrib,hy,hz,trace_add,add_smul]
  · intro c Y hy
    simp only [map_smul,← Finset.smul_sum,hy,trace_smul,smul_assoc]
  · intro Y hy; rw [e Y hy,hy.2,one_smul]

/-- Fix any one of the possible decoders and apply that same decoder
to every branch. Its nonnegative overlaps then sum to one. -/
theorem Hidden.one_label (h : Hidden send recover) (i : κ) :
    overlap ((recover i).comp (send i)) ≤ 1 := by
  obtain ⟨σ,hσ,e⟩ := h.average
  let B : Choi.Map ι ι := ∑ j, (recover i).comp (send j)
  have sum (X : M) : ∑ j, ((recover i).comp (send j)) X = B X := by
    simp [B,LinearMap.sum_apply]
  have fixed (X : M) : B X = X.trace • recover i σ := by
    rw [← sum]
    simp only [LinearMap.comp_apply,← map_sum,e,map_smul]
  have tot := (overlap_sum sum).trans
    (overlap_fixed B (((h.channel i).tp _).trans hσ.2) fixed)
  exact (Finset.single_le_sum (fun j _ =>
    overlap_nonneg (cascade (h.positive j) (h.channel i))) (Finset.mem_univ i)).trans_eq tot

/-- If the label budget is m, the maximally entangled overlap after
decoding is at most m/d² in the normalized convention. -/
theorem Hidden.bound (h : Hidden send recover) :
    ∑ j, overlap ((recover j).comp (send j)) ≤ (Fintype.card κ : ℝ) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.one_label j)

def Exact (send : κ → Choi.Map ι β) (recover : κ → Choi.Map β ι) : Prop :=
  ∀ X ∈ densities ι, ∑ j, recover j (send j X) = X

omit [Fintype β] in
theorem Exact.linear (he : Exact send recover) (X : M) : ∑ j, recover j (send j X) = X := by
  refine by_density (P := fun Y => ∑ j, recover j (send j Y) = Y)
    (by simp) ?_ ?_ he X
  · intro Y Z hy hz; simp only [map_add,Finset.sum_add_distrib,hy,hz]
  · intro c Y hy; simp only [map_smul,← Finset.smul_sum,hy]

/-- Exact recovery averaged over the branches already forces d²
classical labels. Branchwise correction is not part of the hypothesis. -/
theorem labels (h : Hidden send recover) (he : Exact send recover) :
    Fintype.card ι ^ 2 ≤ Fintype.card κ := by
  have eq : ∑ j, overlap ((recover j).comp (send j)) = (Fintype.card ι : ℝ)^2 :=
    (overlap_sum (B := LinearMap.id) (fun X => he.linear X)).trans
      (by simpa using overlap_scale (ι := ι) LinearMap.id (a := 1) (fun _ => (one_smul _ _).symm))
  have p := h.bound
  rw [eq] at p
  exact_mod_cast p

end
end Theory.Teleport
