import math.OpticalDerivatives

/-!
# Uniform comparison of the energy and tensor components
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

variable {D : Set Event}

/-- One bound for all entries of a finite array on a compact set. -/
theorem entries {I J : Type} [Fintype I] [Fintype J] {A : Event → Matrix I J ℝ}
    (ha : ∀ i j, Continuous (fun p => A p i j)) (hk : IsCompact D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ D, ∀ i j, |A p i j| ≤ C := by
  obtain ⟨C,c,h⟩ := common_bound (Finset.univ : Finset (I × J))
    (fun i B => ∀ p ∈ D, ‖A p i.1 i.2‖ ≤ B)
    (fun i _ => hk.exists_bound_of_continuousOn (ha i.1 i.2).continuousOn)
    (fun _ _ _ _ h l p hp => (h p hp).trans l)
  exact ⟨C,c,fun p hp i j => by simpa using h (i,j) (Finset.mem_univ _) p hp⟩

theorem apply3_bound {M : Array3} (hM : Smooth3 M) (hk : IsCompact D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ D, ∀ {x y : Triplet} {b : ℝ}, (∀ i, |x i p - y i p| ≤ b) →
      ∀ i, |apply3 M x i p - apply3 M y i p| ≤ C*b := by
  obtain ⟨C,c,h⟩ := entries (A:=M) (fun i j => (hM i j).continuous) hk
  refine ⟨3*C,by positivity,fun p hp {x y b} hxy i => ?_⟩
  simp only [apply3,Finset.sum_apply,Pi.mul_apply,← Finset.sum_sub_distrib,← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Index, C*b := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (h p hp i j) (hxy j) (abs_nonneg _) c
    _ = _ := by simp [Index,mul_assoc]

theorem lowered_bound {e b f d : Space} {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ i, |e i - f i| ≤ M) (hb : ∀ i, |b i - d i| ≤ M) (i j) :
    |lowered e b i j - lowered f d i j| ≤ M := by
  rcases i with (⟨⟩|i) <;> rcases j with (⟨⟩|j)
  · simpa [lowered]
  · exact he _
  · change |-e i - -f i| ≤ M
    rw [neg_sub_neg,abs_sub_comm]
    exact he _
  change |lowered e b (spaceIdx i) (spaceIdx j) - lowered f d (spaceIdx i) (spaceIdx j)| ≤ M
  rw [space_space,space_space]
  fin_cases i <;> fin_cases j <;>
    simp [CurvedMaxwell.unit,cross_apply,hm] <;>
    first | exact hb _ | rw [neg_add_eq_sub,abs_sub_comm]; exact hb _


variable (F : Frame) {U V : TensorField}

theorem state_congr {p} (he : U p = V p) (i) : state F U i p = state F V i p := by
  cases i <;> simp [state,join3,apply3,electric,magnetic,Finset.sum_apply,he]

def recover (x : Sextet) : TensorField :=
  pairField (apply3 (fun p => (F.Z p)ᵀ) (x ∘ inl)) (apply3 F.W (x ∘ inr))

theorem recover_state (h : ∀ p, (U p)ᵀ = -U p) : recover F (state F U) = U := by
  change pairField (apply3 (fun p => (F.Z p)ᵀ) (apply3 F.Z (electric F U)))
    (apply3 F.W (apply3 F.Z (magnetic U))) = U
  rw [← F.constitutive,F.pull]
  exact rebuild F U h

theorem component_bound (hk : IsCompact D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ D, ∀ {U V : TensorField} {b : ℝ}, 0 ≤ b →
      (∀ x, (U x)ᵀ = -U x) → (∀ x, (V x)ᵀ = -V x) →
      (∀ i, |state F U i p - state F V i p| ≤ b) →
      ∀ i j, |U p i j - V p i j| ≤ C*b := by
  obtain ⟨E,e,hE⟩ := apply3_bound F.z.transpose hk
  obtain ⟨B,b,hB⟩ := apply3_bound F.w hk
  refine ⟨max E B,le_max_of_le_left e,fun p hp {U V m} hm hu hv h i j => ?_⟩
  rw [← recover_state F hu,← recover_state F hv]
  apply lowered_bound (mul_nonneg (le_max_of_le_left e) hm)
  · intro k
    exact (hE p hp (x:=state F U ∘ inl) (y:=state F V ∘ inl) (fun s => h (inl s)) k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  intro k
  exact (hB p hp (x:=state F U ∘ inr) (y:=state F V ∘ inr) (fun s => h (inr s)) k).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)


end
end Theory.WKB
