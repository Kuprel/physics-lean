import FromAxioms.EntropyReadings
import FromAxioms.EntropyVariations
import FromAxioms.PremiseLinks

/-!
# Local heat from reversible thermal probes

Resolve a preparation into finitely many channels. Keep the vacuum
probabilities fixed in the modular reading, including when taking the
derivative. Detailed balance only compares pairs of outcomes, so the
zero of boost energy is arbitrary. Take resolution limits of the
measured variations, without differentiating a limit of functions.
-/
namespace FromAxioms
noncomputable section
open Filter Topology Real Shannon Raychaudhuri Horizon SourceNode

namespace RindlerReadings

structure Probe where
  n : ℕ
  p : ℝ → Fin n → ℝ
  energy : Fin n → ℝ
  smooth : ∀ i, ContDiff ℝ 1 (fun x => p x i)
  pos : ∀ x i, 0 < p x i
  total : ∀ x, ∑ i, p x i = 1

namespace Probe

variable (A : Probe)

def info (x : ℝ) := shannon 1 (A.p x)

def modular (x : ℝ) := ∑ i, (A.p 0 i - A.p x i) * log (A.p 0 i)

def change (x : ℝ) := ∑ i, (A.p x i - A.p 0 i) * A.energy i

def thermal (T : ℝ) : Prop :=
  ∃ j, ∀ i, A.energy i - A.energy j = T * log (A.p 0 j / A.p 0 i)

theorem relative (x : ℝ) : 0 ≤ (A.modular x - A.modular 0) - (A.info x - A.info 0) := by
  let test : EntropyReadings.Probe :=
    ⟨A.n,A.p x,A.p 0,fun i => ⟨A.pos x i,A.pos 0 i⟩,A.total x,A.total 0⟩
  have h : A.info x - A.info 0 ≤ A.modular x := EntropyReadings.relative test
  rw [show A.modular 0 = 0 by simp [modular],sub_zero]
  exact sub_nonneg.mpr h

theorem variations :
    HasDerivAt A.info (deriv A.info 0) 0 ∧ HasDerivAt A.modular (deriv A.info 0) 0 := by
  have d : Differentiable ℝ A.info :=
    EntropyReadings.smooth ⟨A.n,A.p,1,0,A.smooth,A.pos,A.total,fun _ => by simp [info]⟩
  have e : Differentiable ℝ A.modular := by
    unfold modular
    apply Differentiable.fun_sum
    intro i _
    exact ((differentiable_const _).sub ((A.smooth i).differentiable one_ne_zero)).mul
      (differentiable_const _)
  have eq := EntropyVariations.first_law (d 0).hasDerivAt (e 0).hasDerivAt
    (Eventually.of_forall A.relative)
  exact ⟨(d 0).hasDerivAt,eq.symm ▸ (e 0).hasDerivAt⟩

/-- Normalization cancels the unknown common energy offset. -/
theorem identify {T : ℝ} (h : A.thermal T) (x : ℝ) :
    A.change x = T * A.modular x := by
  obtain ⟨j,hj⟩ := h
  let c := A.energy j + T * log (A.p 0 j)
  have step (i : Fin A.n) : (A.p x i - A.p 0 i) * A.energy i =
      T * ((A.p 0 i - A.p x i) * log (A.p 0 i)) + (A.p x i - A.p 0 i) * c := by
    have e := hj i
    rw [Real.log_div (A.pos 0 j).ne' (A.pos 0 i).ne'] at e
    rw [show A.energy i = c - T * log (A.p 0 i) by unfold c; linarith]
    ring
  unfold change modular
  simp_rw [step]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_sub_distrib,
    A.total,A.total,sub_self,zero_mul,add_zero]

theorem heat_variation {T : ℝ} (h : A.thermal T) :
    deriv A.change 0 = T * deriv A.info 0 := by
  rw [funext (A.identify h)]
  exact (A.variations.2.const_mul T).deriv

end Probe
end RindlerReadings

open RindlerReadings

/-- Both limits are readings of first variations. The alphabet can
vary with resolution. The preparation is a two-sided perturbation
of a faithful reference at zero. -/
def RindlerReadings.calibrated (T S Q : ℝ) : Prop :=
  ∃ A : ℕ → Probe, (∀ n, (A n).thermal T) ∧
    Tendsto (fun n => deriv (A n).info 0) atTop (𝓝 S) ∧
    Tendsto (fun n => deriv (A n).change 0) atTop (𝓝 Q)

def RindlerReadings.pencils (ℏ η κ : ℝ) (θ F : ℝ → ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), calibrated (ℏ * κ / (2 * π)) (η * areaChange θ ε) (heat κ F ε)

namespace RindlerReadings

theorem balance {T S Q : ℝ} (h : calibrated T S Q) : Q = T * S := by
  obtain ⟨A,test,area,flux⟩ := h
  exact tendsto_nhds_unique flux ((area.const_mul T).congr'
    (Eventually.of_forall fun n => ((A n).heat_variation (test n)).symm))

theorem jacobson_heat_law {ℏ η κ : ℝ} {θ F : ℝ → ℝ}
    (lab : pencils ℏ η κ θ F) : PremiseLinks.LocalHeat ℏ η κ θ F :=
  lab.mono fun _ test => balance test

/-- Supply the measured heat law directly to the geometric theorem.
Tidal trace and null stress are still evaluated in the same chart. -/
theorem einstein
    (R T : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsSymm) (hT : T.IsSymm)
    (ℏ η κ : ℝ) (hh : ℏ ≠ 0) (hη : η ≠ 0) (hκ : κ ≠ 0)
    (J V K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (F : (Fin 4 → ℝ) → ℝ → ℝ)
    (dev : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0:ℝ), Deviation (J k) (V k) (K k) s)
    (det : ∀ k, IsLightRay k → (J k 0).det ≠ 0)
    (par : ∀ k, IsLightRay k → deformation (J k) (V k) 0 = 0)
    (trace : ∀ k, IsLightRay k → (K k 0).trace = quad R k)
    (stress : ∀ k, IsLightRay k → F k 0 = quad T k)
    (cont : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt (F k) s)
    (lab : ∀ k, IsLightRay k → pencils ℏ η κ (expansion (J k) (V k)) (F k)) :
    ∃ f : ℝ, R + f • Horizon.eta = (8 * π * (1 / (4 * ℏ * η))) • T :=
  PremiseLinks.einstein_from_local_heat R T hR hT ℏ η κ hh hη hκ J V K F
    dev det par trace stress cont (fun k hk => jacobson_heat_law (lab k hk))

end RindlerReadings
end
end FromAxioms
