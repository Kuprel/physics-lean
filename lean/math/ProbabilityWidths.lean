import math.WidthSynthesis
import math.TidalProbeCount

/-!
# An exact test on three histories of transition probabilities

Times, the launch parameter, the two axes and the momentum scale are
specified. The tests require no metric, no field and no propagator.
The realization uses normalized quantum states in the Schrödinger model.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Weyl Weyl.Model WithLp FourierTransform
open scoped Matrix.Norms.Operator ContDiff InnerProductSpace Real

variable {m : ℕ} [NeZero m]

/-- A transition between the evolved packet and its unitary modulation. -/
def overlap (F : Tidal m) (s t : ℝ) (v : Probe m) :=
  let ψ := F.propagator s t (packet m)
  ‖⟪ψ,(system (Axis m)).W (point 0 (toLp 2 v)) ψ⟫_ℂ‖ ^ 2

theorem overlap_eq (F : Tidal m) (s t : ℝ) (v : Probe m) :
    overlap F s t v = F.reading s t v := by
  let ψ := F.propagator s t (packet m)
  have e : 𝓕 (density ψ) (toLp 2 v) =
      ⟪(system (Axis m)).W (point 0 (toLp 2 v)) ψ,ψ⟫_ℂ :=
    (modulated_inner ψ ψ (toLp 2 v)).symm
  change ‖⟪ψ,(system (Axis m)).W (point 0 (toLp 2 v)) ψ⟫_ℂ‖ ^ 2 = ‖𝓕 (density ψ) (toLp 2 v)‖ ^ 2
  rw [e,norm_inner_symm]

theorem normalized (F : Tidal m) (s t : ℝ) (v : Probe m) :
    let ψ := F.propagator s t (packet m)
    ‖ψ‖ = 1 ∧ ‖(system (Axis m)).W (point 0 (toLp 2 v)) ψ‖ = 1 := by
  simp [packet_unit]

private theorem smooth_blocks (F : Tidal m) (sm : ContDiff ℝ ∞ F.K) (s : ℝ)
    (z : Data m) (n : ℕ) : ContDiff ℝ n (J F.K s z) ∧ ContDiff ℝ n (V F.K s z) := by
  have d := deviation F.cont s z
  have j : Differentiable ℝ (J F.K s z) := fun t => (d t).velocity.differentiableAt
  have v : Differentiable ℝ (V F.K s z) := fun t => (d t).law.differentiableAt
  induction n with
  | zero => simpa using! And.intro j.continuous v.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv]
    refine ⟨⟨j,by simp,?_⟩,⟨v,by simp,?_⟩⟩
    · erw [show deriv (J F.K s z) = V F.K s z from funext fun t => (d t).velocity.deriv]
      exact ih.2
    · erw [show deriv (V F.K s z) = (fun t => -(F.K t * J F.K s z t)) from
        funext fun t => (d t).law.deriv]
      exact ((contDiff_infty.mp sm n).mul ih.1).neg

theorem admissible_width (F : Tidal m) (sm : ContDiff ℝ ∞ F.K) (s : ℝ) :
    Width.Admissible (F.width s) s := by
  refine ⟨?_,fun t => (F.blocks s t).1,(F.start s).1,?_⟩
  · let T : Screen m →L[ℝ] Screen m := LinearMap.toContinuousLinearMap
      (transposeLinearEquiv (Fin m) (Fin m) ℝ ℝ).toLinearMap
    have gram (z : Data m) : ContDiff ℝ ∞
        (fun t => J F.K s z t * (J F.K s z t)ᵀ) := by
      have h : ContDiff ℝ ∞ (J F.K s z) :=
        contDiff_infty.mpr fun n => (smooth_blocks F sm s z n).1
      exact h.mul (T.contDiff.comp h)
    exact (gram (1,0)).add (gram (0,1))
  · exact (F.width_rate s s).deriv.trans (by simp [(F.start s).2.1])

namespace Record

abbrev Table := ℝ → Fin 3 → ℝ

def record (F : Tidal 2) (s : ℝ) : Table := fun t i => overlap F s t (three i)

def cost (p : Table) (t : ℝ) (i : Fin 3) := -Real.log (p t i) / π

def decode (p : Table) (t : ℝ) : Screen 2 :=
  let d := cost p t
  let h := (d 2 - d 0 - d 1) / 2
  !![d 0,h;h,d 1]

def Consistent (p : Table) (s : ℝ) :=
  (∀ t i, 0 < p t i) ∧ Width.Admissible (decode p) s

theorem decode_record (F : Tidal 2) (s : ℝ) :
    decode (record F s) = F.width s := by
  funext t
  have c (i : Fin 3) : cost (record F s) t i = three i ⬝ᵥ F.width s t *ᵥ three i := by
    rw [cost,record,overlap_eq,Tidal.log_reading]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decode,c,three,dotProduct,mulVec,Fin.sum_univ_two] <;>
    linarith [(F.width_symm s t).apply 0 1]

theorem sample_cost (p : Table) (t : ℝ) (i : Fin 3) :
    three i ⬝ᵥ decode p t *ᵥ three i = cost p t i := by
  fin_cases i <;> simp [decode,three,dotProduct,mulVec,Fin.sum_univ_two]
  ring

variable {p : Table} {s : ℝ}

theorem Consistent.produces (h : Consistent p s) :
    record h.2.field s = p := by
  funext t i
  rw [record,overlap_eq,Tidal.reading_formula,h.2.realized,sample_cost,cost]
  rw [show -π * (-Real.log (p t i) / π) = Real.log (p t i) by field_simp,Real.exp_log (h.1 t i)]

theorem necessary {F : Tidal 2} (sm : ContDiff ℝ ∞ F.K) (s : ℝ) :
    Consistent (record F s) s := by
  refine ⟨fun t i => ?_,?_⟩
  · rw [record,overlap_eq,Tidal.reading_formula]
    exact Real.exp_pos _
  · rw [decode_record]
    exact admissible_width F sm s

theorem consistent_iff :
    Consistent p s ↔ ∃! F : Tidal 2, ContDiff ℝ ∞ F.K ∧ record F s = p := by
  constructor
  · intro h
    refine ⟨h.2.field,⟨h.2.force_smooth,h.produces⟩,?_⟩
    rintro F ⟨_,e⟩
    have eq : F.K = h.2.field.K := h.2.unique (by rw [← e, decode_record])
    exact (show ∀ A B : Tidal 2, A.K = B.K → A = B by
      intro A B he; cases A; cases B; congr) _ _ eq
  · rintro ⟨F,⟨sm,rfl⟩,_⟩
    exact necessary sm s

end Record
end
end Theory.JacobiEvolution
