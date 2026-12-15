import FromAxioms.PalatiniVariation
import FromAxioms.QuantumField

/-!
# The vacuum term in the metric equation

For finitely many modes the empty-state energy fixes a stress contribution
once the equation of state T_vac = −ρ g and unit spatial volume are chosen.
The stationary equation only sees Λ + κρ. Keeping the same geometry and
all other sources forces the compensating shift of the bare constant.

In a shell model with j² modes at energy h j, the exact quartic
dependence on the cutoff exhibits the size of this adjustment. This is
an obstruction within the stated coupling, not a mechanism for fixing Λ.
-/
namespace FromAxioms.VacuumFreedom
open Matrix Curvature FirstOrderAction PalatiniVariation QuantumField
noncomputable section

variable {M V : Type*} [Fintype M] [AddCommGroup V] [Module ℂ V]

def emptyEnergy (ω : M → ℝ) := ∑ i, ω i / 2

theorem value (ω : M → ℝ) (a ad : M → Module.End ℂ V) {Ω : V}
    (hΩ : ∀ k, a k Ω = 0) (hn : Ω ≠ 0) (ρ : ℝ)
    (h : modeEnergy ω a ad Ω = (ρ : ℂ) • Ω) : ρ = emptyEnergy ω := by
  rw [vacuum_energy ω a ad Ω hΩ, smul_left_inj hn] at h
  apply Complex.ofReal_injective
  simpa [emptyEnergy] using h.symm

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin n → Derivation ℝ A A) (Γ : Conn n A)
    (g gi : Mat n A) (s : A) (T : Mat n A) (κ : ℝ)

def coupled (Λ ρ : ℝ) :=
  Stationary δ Γ g gi s (algebraMap ℝ A Λ) κ (T - ρ • g)

variable (hδ : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1)
    (ht : TorsionFree Γ) (hc : Compatible δ Γ g) (hs : IsUnit s)
    (hv : Volume δ Γ s) (hT : Tᵀ = T)
include hδ hg hi ht hc hs hv hT

theorem effective (Λ ρ : ℝ) :
    coupled δ Γ g gi s T κ Λ ρ ↔
      einstein δ Γ g gi + (Λ + κ*ρ) • g = κ • T := by
  have h : (algebraMap ℝ A Λ) • g = Λ • g := by
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Algebra.smul_def]
  rw [coupled,equation _ _ _ _ _ hδ hg hi ht hc hs hv _ _ _
    (by rw [transpose_sub,hT,transpose_smul,hg]),h,smul_sub,smul_smul,
    eq_sub_iff_add_eq,add_smul,add_assoc]

theorem same_geometry (hn : g ≠ 0) {Λ ρ : ℝ} (base : coupled δ Γ g gi s T κ Λ ρ)
    (Λ' ρ' : ℝ) :
    coupled δ Γ g gi s T κ Λ' ρ' ↔ Λ' = Λ - κ*(ρ'-ρ) := by
  have spec := effective δ Γ g gi s T κ hδ hg hi ht hc hs hv hT
  rw [spec, ← (spec Λ ρ).mp base, add_right_inj,smul_left_inj hn]
  constructor <;> intro e <;> linarith

theorem fixed_coupling (hn : g ≠ 0) (hk : κ ≠ 0) {Λ ρ : ℝ}
    (base : coupled δ Γ g gi s T κ Λ ρ)
    (ω : M → ℝ) (a ad : M → Module.End ℂ V) {Ω : V}
    (hΩ : ∀ k, a k Ω = 0) (hne : Ω ≠ 0) {E : ℝ}
    (he : modeEnergy ω a ad Ω = (E : ℂ) • Ω) :
    coupled δ Γ g gi s T κ Λ (ρ + E) ↔ emptyEnergy ω = 0 := by
  rw [same_geometry δ Γ g gi s T κ hδ hg hi ht hc hs hv hT hn base,
    value ω a ad hΩ hne E he,add_sub_cancel_left]
  constructor
  · intro h
    apply (mul_eq_zero.mp (show κ * emptyEnergy ω = 0 by linarith)).resolve_left hk
  · intro h
    rw [h,mul_zero,sub_zero]

section Shells
omit hδ hg hi ht hc hs hv hT

abbrev Shells (L : ℕ) := Σ k : Fin L, Fin ((k.val + 1)^2)

def levels (L : ℕ) (h : ℝ) (x : Shells L) : ℝ := h * (x.1.val + 1)

theorem quartic (L : ℕ) (h : ℝ) :
    emptyEnergy (levels L h) = h / 8 * L^2 * (L+1 : ℝ)^2 := by
  rw [emptyEnergy, Fintype.sum_sigma]
  simp only [levels,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)+1)^2 * (h*((i:ℝ)+1)/2))]
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

theorem grows (h : ℝ) (hp : 0 < h) :
    StrictMono (fun L => emptyEnergy (levels L h)) := by
  apply strictMono_nat_of_lt_succ
  intro L
  rw [quartic,quartic,Nat.cast_succ]
  have hd : 0 < h * ((L:ℝ)+1)^3 / 2 := by positivity
  linarith

end Shells

theorem bare_adjustment (hn : g ≠ 0) (h : ℝ) (L : ℕ) {Λ : ℝ}
    (base : coupled δ Γ g gi s T κ Λ 0) (Λ' : ℝ) :
    coupled δ Γ g gi s T κ Λ' (emptyEnergy (levels L h)) ↔
      Λ' = Λ - κ * (h / 8 * L^2 * (L+1 : ℝ)^2) := by
  rw [same_geometry δ Γ g gi s T κ hδ hg hi ht hc hs hv hT hn base,
    sub_zero,quartic]

end
end FromAxioms.VacuumFreedom
