import math.ScaledEntropy
import math.ConditionalInformation

/-!
# Entropy balance for a normalized exponential reference

The reference is defined by spectral calculus for an arbitrary finite
Hermitian matrix. The real scale may have either sign or vanish. The
interaction is any unitary, with no commutation hypothesis.
-/
namespace Theory.GibbsBalance
open Matrix Real StrongSubadditivity PureSpectral RelativeEntropy Composite
open Shannon ConditionalInformation
open scoped Kronecker ComplexOrder
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def partition (H : Matrix B B ℂ) (b : ℝ) :=
  (cfc (fun x => exp (-b * x)) H).trace.re

def reference (H : Matrix B B ℂ) (b : ℝ) :=
  cfc (fun x => exp (-b * x) / partition H b) H

def mean (H T : Matrix B B ℂ) := (T * H).trace.re

def divergence (T S : Matrix B B ℂ) := (T * (cfc log T - cfc log S)).trace.re

def output (U : unitaryGroup (A × B) ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :=
  U.val * ρ * star U.val

variable [Nonempty B] {H : Matrix B B ℂ} (hH : H.IsHermitian) (b : ℝ)

include hH in
theorem spectrum :
    0 < partition H b ∧ (reference H b).PosDef ∧ (reference H b).trace = 1 ∧
    cfc log (reference H b) = (-b) • H - log (partition H b) • (1 : Matrix B B ℂ) := by
  let U : Matrix B B ℂ := hH.eigenvectorUnitary
  let p := hH.eigenvalues
  let w (i : B) := exp (-b * p i)
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hv : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have he : H = U * diagR p * Uᴴ := hH.spectral_theorem
  have z : partition H b = ∑ i, w i := by
    rw [partition,of_spectrum hH hu hv he,trace_mul_cycle,hv,Matrix.one_mul,diagR,trace_diagonal]
    simp only [Complex.re_sum,Complex.ofReal_re,Function.comp_apply,w,p]
  have pos : 0 < partition H b := by
    rw [z]
    exact Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  let d (i : B) := w i / partition H b
  have hd : reference H b = U * diagR d * Uᴴ := of_spectrum hH hu hv he _
  have pd : (diagR d).PosDef :=
    PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨div_pos (exp_pos _) pos,rfl⟩
  have iu : IsUnit U := ⟨⟨U,Uᴴ,hu,hv⟩,rfl⟩
  have pr : (reference H b).PosDef := hd.symm ▸
    pd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit iu)
  refine ⟨pos,pr,?_,?_⟩
  · rw [hd,trace_mul_cycle,hv,Matrix.one_mul,diagR,trace_diagonal,
      ← Complex.ofReal_sum]
    simp only [d,← Finset.sum_div,← z,div_self pos.ne',Complex.ofReal_one]
  · have logd : diagR (log ∘ d) =
        (-b) • diagR p - log (partition H b) • (1 : Matrix B B ℂ) := by
      rw [ScaledEntropy.scale_diag,← Matrix.diagonal_one,← diagonal_smul,diagR,diagR,
        diagonal_sub]
      congr 1
      funext i
      simp [d,w,log_div (exp_pos _).ne' pos.ne',Complex.real_smul]
    rw [of_spectrum pr.isHermitian hu hv hd,logd,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,hu,← he]

include hH in
theorem relative {T : Matrix B B ℂ} (hp : T.PosSemidef) (ht : T.trace = 1) :
    relativeEntropy T (reference H b) = ↑(divergence T (reference H b)) ∧
    0 ≤ divergence T (reference H b) ∧
    (divergence T (reference H b) = 0 ↔ T = reference H b) ∧
    b * (mean H T - mean H (reference H b)) =
      vonNeumann 1 T - vonNeumann 1 (reference H b) + divergence T (reference H b) := by
  obtain ⟨_,pd,tr,lg⟩ := spectrum hH b
  have supp : Supported T (reference H b) := by
    apply (supported_iff_kernel hp pd.posSemidef).mpr
    intro v hv
    have z : v = 0 := Matrix.mulVec_injective_of_isUnit pd.isUnit (by rwa [mulVec_zero])
    rw [z,mulVec_zero]
  have eq : relativeEntropy T (reference H b) = ↑(divergence T (reference H b)) :=
    of_support supp
  refine ⟨eq,?_,?_,?_⟩
  · have a := RelativeEntropy.nonneg hp pd.posSemidef ht tr
    rwa [eq,← EReal.coe_zero,EReal.coe_le_coe_iff] at a
  · have a := RelativeEntropy.eq_zero_iff hp pd.posSemidef ht tr
    rwa [eq,← EReal.coe_zero,EReal.coe_eq_coe_iff] at a
  · have cross (M : Matrix B B ℂ) (hm : M.trace = 1) :
        (M * cfc log (reference H b)).trace.re = -b * mean H M - log (partition H b) := by
      rw [lg,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
        trace_sub,trace_smul,trace_smul,hm]
      simp [mean,Complex.real_smul]
    rw [divergence,Matrix.mul_sub,trace_sub,Complex.sub_re,vonNeumann,vonNeumann,
      cross T ht,cross _ tr]
    ring

variable {ρ : Matrix (A × B) (A × B) ℂ}

include hH in
theorem balance (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hb : ptraceA ρ = reference H b)
    (U : unitaryGroup (A × B) ℂ) :
    let σ := output U ρ
    b * (mean H (ptraceA σ) - mean H (ptraceA ρ)) =
      vonNeumann 1 (ptraceB ρ) - vonNeumann 1 (ptraceB σ) +
        (mutualInformation 1 σ - mutualInformation 1 ρ) + divergence (ptraceA σ) (ptraceA ρ) ∧
    relativeEntropy (ptraceA σ) (ptraceA ρ) = ↑(divergence (ptraceA σ) (ptraceA ρ)) := by
  intro σ
  have hs := Capacity.unitary_keeps_states U.val ρ (Unitary.coe_star_mul_self U) hp ht
  have ps : σ.PosSemidef := hs.1
  have tr : σ.trace = 1 := hs.2.1
  have hu : vonNeumann 1 σ = vonNeumann 1 ρ := vonNeumann_unitary 1 hp U
  obtain ⟨e,_,_,a⟩ := relative hH b (ptraceA_posSemidef ps) ((ptraceA_trace σ).trans tr)
  rw [hb]
  refine ⟨?_,e⟩
  rw [mutualInformation,mutualInformation,hb,hu,a]
  ring

include hH in
theorem sharp (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hb : ptraceA ρ = reference H b)
    (independent : ρ = ptraceB ρ ⊗ₖ ptraceA ρ) (U : unitaryGroup (A × B) ℂ) :
    let σ := output U ρ
    let gain := b * (mean H (ptraceA σ) - mean H (ptraceA ρ))
    let drop := vonNeumann 1 (ptraceB ρ) - vonNeumann 1 (ptraceB σ)
    drop ≤ gain ∧ (gain = drop ↔ σ = ptraceB σ ⊗ₖ ptraceA σ ∧ ptraceA σ = ptraceA ρ) := by
  intro σ gain drop
  have hs := Capacity.unitary_keeps_states U.val ρ (Unitary.coe_star_mul_self U) hp ht
  have ps : σ.PosSemidef := hs.1
  have tr : σ.trace = 1 := hs.2.1
  have hz : mutualInformation 1 ρ = 0 := sub_eq_zero.mpr
    ((vonNeumann_subadd_eq_iff 1 one_pos hp ht).mpr independent).symm
  have hi := mutual_nonneg 1 one_pos ps tr
  have prod : mutualInformation 1 σ = 0 ↔ σ = ptraceB σ ⊗ₖ ptraceA σ := by
    rw [mutualInformation,sub_eq_zero,eq_comm,vonNeumann_subadd_eq_iff 1 one_pos ps tr]
  obtain ⟨_,hd,z,_⟩ := relative hH b (ptraceA_posSemidef ps) ((ptraceA_trace σ).trans tr)
  have e : gain = drop + (mutualInformation 1 σ - mutualInformation 1 ρ) +
      divergence (ptraceA σ) (ptraceA ρ) := (balance hH b hp ht hb U).1
  rw [hz,sub_zero,hb] at e
  refine ⟨by linarith only [e,hi,hd],?_⟩
  rw [← prod,hb,← z]
  constructor
  · intro a
    constructor <;> linarith only [e,hi,hd,a]
  · rintro ⟨a,b⟩
    rw [e,a,b,add_zero,add_zero]

end
end Theory.GibbsBalance
