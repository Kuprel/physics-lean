import math.D3Dictionary
import math.PeriodicEnergyTest

/-!
# Low-charge obstructions for the traceless theory

The charge-zero brane would duplicate the vacuum. The charge-one
brane has no target even if the proposed isometry moves the vacuum.
Each mismatch is witnessed by the specified one-brane state in
the first period.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Real MatrixOscillator MatrixOscillator.TraceBasis EnergyMultiplicities
open scoped InnerProductSpace Classical

variable {N : ℕ} {P : Slot N → Prop}

theorem single_level (j : Slot N) (h : P j) :
    single j h ∈ level (evolution P) j.val := by
  have d : indexDegree (oneIndex j h) = j.val := by
    change degree (Pattern.profile (m := 1) (fun _ => j)) = _
    rw [degree_list]
    simp
  exact d ▸ BosonLevels.on_basis (indexDegree (P := P)) (oneIndex j h)

theorem distinct (j : Slot N) (h : P j) :
    ⟪vacuum P,single j h⟫_ℂ = 0 :=
  BosonLevels.orthonormal.2 (show zeroIndex P ≠ oneIndex j h from fun e =>
    zero_ne_one (show (0:ℕ) = 1 from congrArg Sigma.fst e))

theorem low_weight {a : Counts N} (h : charge a < 2) : a = 0 := by
  ext i
  change a i = 0
  by_contra ne
  have w : TraceBasis.size i ≤ charge a := Finsupp.le_weight_of_ne_zero' TraceBasis.size ne
  unfold TraceBasis.size at w
  omega

variable [NeZero N]

theorem low_miss (j : Slot N) (d : j.val < 2) (x : MatrixSpace N)
    (z : j.val = 0 → ⟪empty N,x⟫_ℂ = 0) :
    x ∈ (level (matrixFlow N) j.val)ᗮ := by
  let : Finite {i : Counts N // charge i = j.val} := finite_shell N j.val
  rw [natural_level total_vectors frequency_vector j.val,Submodule.mem_orthogonal']
  change Submodule.span ℂ _ ≤ LinearMap.ker (innerSL ℂ x).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  change ⟪x,vector a.val⟫_ℂ = 0
  rw [inner_eq_zero_symm]
  have g := low_weight (a.property.trans_lt d)
  have e : j.val = 0 := a.property.symm.trans (by rw [g,charge,map_zero])
  rw [g,← on_counts,on_empty]
  exact z e

theorem low_error (j : Slot N) (h : P j) (d : j.val < 2)
    (U : States P →ₗᵢ[ℂ] MatrixSpace N) (start : j.val = 0 → U (vacuum P) = empty N) :
    ∃ t ∈ Set.Icc (0:ℝ) (2*π),
      ‖U ((evolution P).U t (single j h)) - (matrixFlow N).U t (U (single j h))‖ ^ 2 = 2 := by
  have m := low_miss j d (U (single j h)) (fun e => by
    rw [← start e,U.inner_map_map,distinct])
  have n : ‖U (single j h)‖ = 1 := (U.norm_map _).trans (BosonLevels.orthonormal.1 _)
  obtain ⟨t,ht,r⟩ := separation (full_turn total_states state_level) j.val m n
  exact ⟨t,ht,by rw [single_level j h t,map_smul,r]⟩

theorem charge_one_error (j : Slot N) (h : P j) (d : j.val = 1)
    (U : States P →ₗᵢ[ℂ] MatrixSpace N) :
    ∃ t ∈ Set.Icc (0:ℝ) (2*π),
      ‖U ((evolution P).U t (single j h)) - (matrixFlow N).U t (U (single j h))‖ ^ 2 = 2 :=
  low_error j h (by omega) U (fun e => False.elim (by omega))

theorem necessary (U : States P →ₗᵢ[ℂ] MatrixSpace N)
    (start : U (vacuum P) = empty N)
    (time : ∀ t x, U ((evolution P).U t x) = (matrixFlow N).U t (U x)) :
    ∀ j, P j → scalarPartner j := by
  intro j hj
  apply (partner_iff j).mpr
  by_contra! d
  obtain ⟨t,_,e⟩ := low_error j hj d U (fun _ => start)
  rw [time,sub_self,norm_zero] at e
  norm_num at e

end
end Theory.Giant
