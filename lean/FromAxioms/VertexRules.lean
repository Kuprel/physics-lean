import FromAxioms.LocalSpin
import FromAxioms.ParticleExchange
import FromAxioms.HiggsTerms

/-!
# Spin selection in a leading interaction

A full turn on each ordinary external particle is compared with its
local field's spacelike exchange test. Tensor components may carry any
additional pairs of spinor indices. A nonzero invariant multilinear
vertex then has an even number of negative exchange signs. In the
dimension-four truncation this leaves a single fermion pair, with at
most one derivative or scalar. Hypercharge selects the possible
left-right terms for one doublet.
-/
namespace FromAxioms.VertexRules
open AllParticles ParticleExchange SpinParticle Wigner Finset SpectralBoost
noncomputable section

def Field (l : Label) (ε : ℝ) :=
  ordinary l ∧ ∃ (k : ℕ) (S T : Spectrum (index l + 2*k)) (x : ℝ),
    0 < x ∧ (ε = 1 ∨ ε = -1) ∧ (S.μ ≠ 0 ∨ T.μ ≠ 0) ∧ LocalSpin.LocalAt S T ε x

theorem rotation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : SharpMass.Action H} (hu : SharpMass.Eligible U)
    {ε : ℝ} (hf : ∀ l, Represents U l → Field l ε) :
    (ε = 1 ∨ ε = -1) ∧ ∀ v : H, U fullTurn v = (ε:ℂ) • v := by
  obtain ⟨l,hl,_⟩ := (all_particles U).mp hu
  obtain ⟨_,k,S,T,x,hx,hs,hn,ht⟩ := hf l hl
  have he := (LocalSpin.statistics S T hx hs hn ht).1
  rw [pow_add,pow_mul,neg_one_sq,one_pow,mul_one] at he
  refine ⟨hs,fun v => ?_⟩
  rw [turn hl,he]
  push_cast
  rfl

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (U : ∀ i, SharpMass.Action (H i)) (hu : ∀ i, SharpMass.Eligible (U i))
    (ε : ι → ℝ) (hf : ∀ i l, Represents (U i) l → Field l (ε i))
    (V : MultilinearMap ℂ H ℂ)
    (hv : ∃ w, V w ≠ 0)
    (sym : ∀ w, V (fun i => U i fullTurn (w i)) = V w)

def fermions (ε : ι → ℝ) := (univ.filter fun i => ε i = -1).card

include hu hf hv sym in
theorem parity : Even (fermions ε) := by
  obtain ⟨w,hw⟩ := hv
  let c := fun i => if ε i = -1 then (-1:ℂ) else 1
  have he (i : ι) : U i fullTurn (w i) = c i • w i := by
    have h := rotation (hu i) (hf i)
    rw [h.2]
    rcases h.1 with h|h <;> norm_num [c,h]
  have h := sym w
  simp_rw [he] at h
  rw [V.map_smul_univ,smul_eq_mul,mul_eq_right₀ hw] at h
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp
  simpa [c,fermions,← prod_filter] using h

include hu hf hv sym in
theorem leading_pair (d h f r : ℕ) (matter : 0 < fermions ε)
    (dim : 3 * fermions ε + 2*h + 2*d + 4*f + 4*r ≤ 8) :
    fermions ε = 2 ∧ f = 0 ∧ r = 0 ∧ d+h ≤ 1 := by
  obtain ⟨k,hk⟩ := parity U hu ε hf V hv sym
  omega

open HiggsTerms Charges AnomalyTraces

def scalarCharge : Option Scalar → ℝ
  | none => 0
  | some H => charge H

include hu hf hv sym in
theorem nondifferentiated {q e : ℝ} (hqe : Cancel (family q e))
    (L : Doublet) (R : Singlet) (B : Option Scalar) (f r : ℕ)
    (matter : 0 < fermions ε)
    (dim : 3 * fermions ε + 2*B.toList.length + 4*f + 4*r ≤ 8)
    (neutral : -left q e L + scalarCharge B + right q e R = 0) :
    fermions ε = 2 ∧ f = 0 ∧ r = 0 ∧
      ((L = .quark ∧ R = .up ∧ B = some .conjugate) ∨
       (L = .quark ∧ R = .down ∧ B = some .direct) ∨
       (L = .lepton ∧ R = .electron ∧ B = some .direct)) := by
  obtain ⟨hn,hf',hr,_⟩ := leading_pair U hu ε hf V hv sym 0 B.toList.length f r matter
    (by simpa using dim)
  refine ⟨hn,hf',hr,?_⟩
  cases B with
  | none => exact False.elim (bare_mass_forbidden hqe L R (by simpa [scalarCharge] using neutral))
  | some H => simpa using (yukawa hqe L R H).mp neutral

end
end FromAxioms.VertexRules
