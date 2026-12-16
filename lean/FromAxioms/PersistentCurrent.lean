import FromAxioms.RingEigenstates

/-!
# Spectrum and persistent current of a charged particle on a ring

The moment of inertia is m R². The wave uses normalized angle measure
dθ/(2π). Charge can have either sign. A flux quantum permutes the
integer labels. At crossings we retain both branches and their currents.
-/
namespace FromAxioms.FluxRing
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Real
open Complex
open ChargedTransport
open scoped ComplexConjugate

theorem mode_unit (n : ℤ) (t : ℝ) : mode n t * conj (mode n t) = 1 := by
  rw [mul_conj,normSq_eq_norm_sq,mode,phase_norm]
  norm_num

theorem Stationary.shift {b ev : ℝ} {f g : Wave} (h : Stationary b ev f g) (k : ℤ) :
    Stationary (b+k) ev (mode k * f) (mode k * g) := by
  have hd (t) : HasDerivAt (mode k) (mode k t * (I*k)) t := by
    simpa [mode] using! phase_deriv k (hasDerivAt_id' t)
  refine ⟨?_,fun t => ?_,fun t => ?_,fun t => ?_,fun t => ?_⟩
  · intro he
    apply h.nonzero
    ext t
    exact (mul_eq_zero.mp (congrFun he t)).resolve_left (phase_ne k t)
  · rw [Pi.mul_apply,Pi.mul_apply,mode_seam k t,h.seam t]
  · rw [Pi.mul_apply,Pi.mul_apply,mode_seam k t,h.seamP t]
  · convert (hd t).mul (h.first t) using 1 <;> try rfl
    simp only [Pi.mul_apply,ofReal_add,ofReal_intCast]
    ring
  · convert (hd t).mul (h.second t) using 1 <;> try rfl
    simp only [Pi.mul_apply,ofReal_add,ofReal_intCast]
    ring

structure RingData where
  hbar : ℝ
  inertia : ℝ
  q : ℝ
  hpos : 0 < hbar
  ipos : 0 < inertia
  charged : q ≠ 0

namespace RingData
variable (r : RingData)

/-- The signed quantum simplifies relabeling for negative charges. -/
def quantum := 2 * π * r.hbar / r.q
def offset (Φ : ℝ) := r.q * Φ / (2 * π * r.hbar)
def scale := r.hbar^2 / (2*r.inertia)
def energy (n : ℤ) (Φ : ℝ) := r.scale * (n - r.offset Φ)^2
def current (n : ℤ) (Φ : ℝ) := r.q * r.hbar / (2 * π * r.inertia) * (n - r.offset Φ)
def chargeFlow (f g : Wave) (t : ℝ) :=
  r.q * r.hbar / (2 * π * r.inertia) * (g t * conj (f t)).re

theorem wave_current (n : ℤ) (Φ t : ℝ) :
    r.chargeFlow (mode n) (momentum n (r.offset Φ)) t = r.current n Φ := by
  rw [chargeFlow,momentum,mul_assoc _ (mode n t),mode_unit,mul_one]
  simp [current]

theorem flow_shift (f g : Wave) (k : ℤ) (t : ℝ) :
    r.chargeFlow (mode k * f) (mode k * g) t = r.chargeFlow f g t := by
  simp only [chargeFlow,Pi.mul_apply,map_mul]
  rw [show mode k t * g t * (conj (mode k t) * conj (f t)) =
      mode k t * conj (mode k t) * (g t * conj (f t)) by ring,mode_unit,one_mul]

theorem slope (n : ℤ) (Φ : ℝ) :
    HasDerivAt (r.energy n) (-r.current n Φ) Φ := by
  have hd : HasDerivAt r.offset (r.q / (2 * π * r.hbar)) Φ := by
    simpa only [mul_one] using! (((hasDerivAt_id' Φ).const_mul r.q).div_const (2 * π * r.hbar))
  have he := (((hd.const_sub (n:ℝ)).pow 2).const_mul r.scale)
  change HasDerivAt (r.energy n) _ Φ at he
  convert he using 1
  have hh := r.hpos.ne'
  have hi := r.ipos.ne'
  unfold current scale
  field_simp
  ring
end RingData


namespace RingData
variable (r : RingData)

theorem scale_pos : 0 < r.scale := div_pos (pow_pos r.hpos _) (mul_pos two_pos r.ipos)

def spectrum (Φ : ℝ) : Set ℝ := {E | ∃ f g, Stationary (r.offset Φ) (E / r.scale) f g}

def branches (Φ : ℝ) := Set.range (fun n : ℤ => (r.energy n Φ,r.current n Φ))

theorem spectrum_eq (Φ E : ℝ) : E ∈ r.spectrum Φ ↔ ∃ n, E = r.energy n Φ := by
  rw [spectrum,Set.mem_ofPred_eq,eigenvalues]
  exact exists_congr fun n => by rw [div_eq_iff r.scale_pos.ne',mul_comm,energy]

theorem offset_shift (Φ : ℝ) (k : ℤ) :
    r.offset (Φ + k*r.quantum) = r.offset Φ + k := by
  have hq := r.charged
  have hh := r.hpos.ne'
  unfold offset quantum
  field_simp

theorem relabel (Φ : ℝ) (n k : ℤ) :
    r.energy (n+k) (Φ + k*r.quantum) = r.energy n Φ ∧
    r.current (n+k) (Φ + k*r.quantum) = r.current n Φ := by
  simp [energy,current,offset_shift,add_sub_add_right_eq_sub]

theorem period (k : ℤ) : Function.Periodic r.spectrum (k*r.quantum) ∧
    Function.Periodic r.branches (k*r.quantum) := by
  constructor
  · intro Φ
    ext E
    rw [spectrum_eq,spectrum_eq]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨n-k,by simpa using (r.relabel Φ (n-k) k).1⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n+k,(r.relabel Φ n k).1.symm⟩
  · intro Φ
    ext p
    constructor
    · rintro ⟨n,rfl⟩
      refine ⟨n-k,?_⟩
      exact Prod.ext (by simpa using (r.relabel Φ (n-k) k).1.symm)
        (by simpa using (r.relabel Φ (n-k) k).2.symm)
    · rintro ⟨n,rfl⟩
      exact ⟨n+k,Prod.ext (r.relabel Φ n k).1 (r.relabel Φ n k).2⟩

def fluxQuantum := 2 * π * r.hbar / |r.q|

theorem positive_quantum : 0 < r.fluxQuantum :=
  div_pos (mul_pos (mul_pos two_pos Real.pi_pos) r.hpos) (abs_pos.mpr r.charged)

theorem physical_period : Function.Periodic r.spectrum r.fluxQuantum ∧
    Function.Periodic r.branches r.fluxQuantum := by
  rcases le_total 0 r.q with h|h
  · simpa [fluxQuantum,quantum,abs_of_nonneg h] using r.period 1
  · simpa [fluxQuantum,quantum,abs_of_nonpos h,div_neg] using r.period (-1)

/-- At an exact half-integer, round chooses the higher label. -/
def ground (Φ : ℝ) := r.energy (round (r.offset Φ)) Φ
def groundCurrent (Φ : ℝ) := r.current (round (r.offset Φ)) Φ

theorem ground_min (Φ : ℝ) : IsLeast (r.spectrum Φ) (r.ground Φ) := by
  refine ⟨(r.spectrum_eq Φ _).mpr ⟨_,rfl⟩,?_⟩
  intro E hE
  obtain ⟨n,rfl⟩ := (r.spectrum_eq Φ E).mp hE
  apply mul_le_mul_of_nonneg_left _ r.scale_pos.le
  rw [← sq_abs,← sq_abs ((n:ℝ) - r.offset Φ),abs_sub_comm _ (r.offset Φ),
    abs_sub_comm (n:ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (round_le _ _) _

theorem ground_period (k : ℤ) :
    Function.Periodic r.ground (k*r.quantum) ∧
    Function.Periodic r.groundCurrent (k*r.quantum) := by
  constructor <;> intro Φ
  · rw [ground,offset_shift,round_add_intCast,(r.relabel Φ _ k).1]; rfl
  · rw [groundCurrent,offset_shift,round_add_intCast,(r.relabel Φ _ k).2]; rfl
end RingData


namespace RingData
variable (r : RingData)

theorem ground_slope {Φ : ℝ} {n : ℤ} (h : |r.offset Φ - n| < 1/2) :
    HasDerivAt r.ground (-r.groundCurrent Φ) Φ := by
  have hc : Continuous r.offset := by unfold offset; fun_prop
  have hh : ∀ᶠ x in 𝓝 Φ, round (r.offset x) = n := by
    filter_upwards [((hc.sub continuous_const).abs.continuousAt (x := Φ)).eventually
      (gt_mem_nhds h)] with x hx
    apply round_eq_iff.mpr
    obtain ⟨hl,hr⟩ := abs_lt.mp (show |r.offset x - n| < 1/2 from hx)
    exact ⟨by linarith,by linarith⟩
  rw [groundCurrent,hh.self_of_nhds]
  exact (r.slope n Φ).congr_of_eventuallyEq (hh.mono fun x hx => by simp [ground,hx])

theorem crossing {Φ : ℝ} {n : ℤ} (h : r.offset Φ = n + 1/2) :
    r.energy n Φ = r.ground Φ ∧ r.energy (n+1) Φ = r.ground Φ ∧
    r.current n Φ = -r.current (n+1) Φ ∧ ¬ DifferentiableAt ℝ r.ground Φ := by
  have he : r.energy (n+1) Φ = r.ground Φ := by
    have hr : round (r.offset Φ) = n+1 := by
      rw [round_eq_iff,h,mem_Ico]
      push_cast
      constructor <;> linarith
    rw [ground,hr]
  have he' : r.energy n Φ = r.ground Φ := by
    rw [← he,energy,energy,h]
    push_cast
    ring
  refine ⟨he',he,?_,?_⟩
  · rw [current,current,h]
    push_cast
    ring
  · intro hd
    have hs (k : ℤ) (hk : r.energy k Φ = r.ground Φ) :
        -r.current k Φ - deriv r.ground Φ = 0 := by
      have hm : IsLocalMin (r.energy k - r.ground) Φ := by
        apply Eventually.of_forall
        intro x
        simp only [Pi.sub_apply,hk,sub_self]
        exact sub_nonneg.mpr ((r.ground_min x).2 ((r.spectrum_eq x _).mpr ⟨k,rfl⟩))
      exact hm.hasDerivAt_eq_zero ((r.slope k Φ).sub hd.hasDerivAt)
    have heq := sub_eq_zero.mp (hs n he')
    rw [← sub_eq_zero.mp (hs _ he),neg_inj,current,current] at heq
    have hn : r.q * r.hbar / (2 * π * r.inertia) ≠ 0 :=
      div_ne_zero (mul_ne_zero r.charged r.hpos.ne')
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) r.ipos.ne')
    have ha := mul_left_cancel₀ hn heq
    push_cast at ha
    linarith
end RingData


end
end FromAxioms.FluxRing
