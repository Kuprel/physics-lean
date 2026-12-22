import math.CPTJost
import physics.CPTSpin

/-! # Jost configurations and the analytic CPT identity -/
namespace Theory.CPT
open Complex Set Filter Topology
open scoped Real
noncomputable section

variable {n : ℕ} {A : Type*}

theorem orbit_endpoint (x : RealPoints n) :
    orbit x Spin.endpoint = embed (-x) ∧ orbit x (-Spin.endpoint) = embed (-x) := by
  have e : 2*Spin.endpoint = π*I := by unfold Spin.endpoint; ring
  have hc : cosh (π*I) = -1 := by simpa using cosh_add_pi_mul_I 0
  have hs : sinh (π*I) = 0 := by simpa using sinh_add_pi_mul_I 0
  constructor <;> ext i j <;> fin_cases j <;> simp [orbit,turn,embed,mul_neg,e,hc,hs]

namespace Continuation
variable {s : A → Spin} {K : Kernel A} (M : Continuation s K)
include M

theorem endpoints (a : Fin n → A) {x : RealPoints n} (hx : x ∈ patch n) :
    W K a (embed (-x)) = sign s (List.ofFn a) * W K a (embed x) ∧
    W K a (embed (-x)) = grade s (List.ofFn a) * W K a (embed (-x)) := by
  have h : EqOn (W K a ∘ orbit x) (fun u => action s a u * W K a (embed x)) univ :=
    real_line ((M.analytic a).comp ((orbit_entire x).differentiableOn.analyticOnNhd
      isOpen_univ) (fun u _ => M.paths hx u))
      (((action_entire s a).mul_const (W K a (embed x))).differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (mem_univ 0) (Eventually.of_forall (M.covariance a hx))
  have hp := h (mem_univ Spin.endpoint)
  have hm := h (mem_univ (-Spin.endpoint))
  simp only [Function.comp_apply,(orbit_endpoint x).1,action,Spin.positive] at hp
  simp only [Function.comp_apply,(orbit_endpoint x).2,action,Spin.negative,alt,mul_assoc] at hm
  exact ⟨hp,hm.trans (congrArg (grade s (List.ofFn a) * ·) hp.symm)⟩

theorem spacelike (a : Fin n → A) {x : RealPoints n} (hx : x ∈ patch n) :
    W K (rev a) (invert (embed x)) = phase s (List.ofFn a) * W K a (embed x) := by
  obtain ⟨inv,ev⟩ := M.endpoints a hx
  let k := fun p : A × Point => s p.1
  have g : grade k (slots a (-x)) = grade s (List.ofFn a) := by
    simp [grade,slots,k,product,Function.comp_def]
  have t : twist k (slots a (-x)) = twist s (List.ofFn a) := by
    simp [twist,slots,k,product,Function.comp_def]
  have h := phase_reverse k (M.locality a hx) (by rw [g,eval_slots]; exact ev)
  rw [eval_rev,t,eval_slots] at h
  rw [h,inv,spin_phase,mul_assoc]

theorem analytic_cpt (a : Fin n → A) (z : Points n) (hz : z ∈ M.U n) :
    W K (rev a) (invert z) = phase s (List.ofFn a) * W K a z := by
  have hf : AnalyticOnNhd ℂ (W K (rev a) ∘ invert) (M.U n) :=
    (M.analytic _).comp (invert_entire.mono (subset_univ _)) (M.identityDomain n)
  have hg : AnalyticOnNhd ℂ (fun y => phase s (List.ofFn a) * W K a y) (M.U n) :=
    analyticOnNhd_const.mul (M.analytic a)
  exact unique (M.opened n) (M.connected n) patch_open base_mem (M.real_patch base_mem)
    hf hg (fun _ h => M.spacelike a h) hz

end Continuation
end
end Theory.CPT
