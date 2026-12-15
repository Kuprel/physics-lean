import FromAxioms.UniversalWard

/-!
# Charge quantization by a finite family of frame tests

For any positive number of identical generations, the four tests fix
the same charges. With a right-handed neutrino the tests leave a line.
Invariance of a nonzero Majorana term fixes a point on that line.
-/
namespace FromAxioms.ChargeTests
open Charges AnomalyTraces ChiralRegulator RegulatedWard UniversalWard
noncomputable section

def copies (n : ℕ) (l : List Kind) := (List.replicate n l).flatten

theorem copies_iff {n : ℕ} (hn : 0 < n) (l : List Kind) :
    Consistent (copies n l) ↔ Consistent l := by
  have mul (F : List Kind → ℝ) (h0 : F [] = 0) (ha : ∀ a b, F (a++b) = F a + F b) :
      F (copies n l) = n * F l := by
    clear hn
    induction n with
    | zero => simpa [copies] using h0
    | succ n ih =>
      rw [show copies (n+1) l = l ++ copies n l by simp [copies,List.replicate_succ],
        ha,ih,Nat.cast_succ]
      ring
  have hp : (n:ℝ) ≠ 0 := by positivity
  simp only [Consistent,mul _ rfl strongSum_append,mul _ rfl weakSum_append,
    mul _ rfl gravitySum_append,mul _ rfl cubicSum_append,mul_eq_zero,hp,false_or]

theorem allowed (q e : ℝ) : Allowed (family q e) := by
  intro k h
  simp [family] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp

theorem copies_allowed {l : List Kind} (hl : Allowed l) (n : ℕ) : Allowed (copies n l) := by
  intro k hk
  unfold copies at hk
  obtain ⟨L,hL,hk'⟩ := List.mem_flatten.mp hk
  have he : L = l := (List.mem_replicate.mp hL).2
  exact hl k (he ▸ hk')

variable {g : Kind → ℝ} {τ : ℝ} (ht : 0 < τ) {B C : Background}
    (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)

include ht hi

theorem quantization {q e : ℝ} {n : ℕ} (hn : 0 < n)
    (G : Gravity (copies n (family q e)) g)
    (D : Geometry (Channels (copies n (family q e)))) :
    four (copies n (family q e)) g τ D B C ↔ q = 2/3 ∧ e = -1 := by
  rw [four_iff G D B C ht (copies_allowed (allowed q e) n) hi,
    copies_iff hn,charges_forced]

theorem predictions {q e : ℝ} {n : ℕ} (hn : 0 < n)
    (G : Gravity (copies n (family q e)) g)
    (D : Geometry (Channels (copies n (family q e))))
    (h : four (copies n (family q e)) g τ D B C) :
    down q = -1/3 ∧ neutrino e = 0 ∧ proton q = 1 ∧ neutron q = 0 ∧
      ∀ Z N : ℕ, Z * proton q + Z * e + N * neutron q = 0 := by
  obtain ⟨rfl,rfl⟩ := (quantization ht hi hn G D).mp h
  norm_num [down,neutrino,proton,neutron]

theorem singlet {q e : ℝ} (G : Gravity (familyWithNeutrino q e) g)
    (D : Geometry (Channels (familyWithNeutrino q e))) :
    four (familyWithNeutrino q e) g τ D B C ↔ 3*q+e = 1 := by
  have hl : Allowed (familyWithNeutrino q e) := by
    intro k hk
    rcases List.mem_append.mp hk with hf|hs
    · exact allowed q e k hf
    · obtain rfl := List.mem_singleton.mp hs
      simp
  rw [four_iff G D B C ht hl hi,charges_with_right_handed_neutrino]

omit ht hi in
theorem phase_fixed {q : ℝ} {m : ℂ} (hm : m ≠ 0)
    (h : ∀ t : ℝ, Complex.exp ((2*q*t : ℝ)*Complex.I) * m = m) : q = 0 := by
  have h0 (t : ℝ) : Complex.exp ((2*q*t : ℝ)*Complex.I) = 1 := (mul_eq_right₀ hm).mp (h t)
  by_contra hq
  have hx := h0 (Real.pi/(2*q))
  rw [mul_div_cancel₀ _ (by positivity : 2*q ≠ 0),Complex.exp_pi_mul_I] at hx
  norm_num at hx

theorem majorana {q e : ℝ} (G : Gravity (familyWithNeutrino q e) g)
    (D : Geometry (Channels (familyWithNeutrino q e))) {m : ℂ} (hm : m ≠ 0)
    (h : ∀ t : ℝ, Complex.exp ((2*neutrino e*t : ℝ)*Complex.I) * m = m) :
    four (familyWithNeutrino q e) g τ D B C ↔ q = 2/3 ∧ e = -1 := by
  have he := phase_fixed hm h
  unfold neutrino at he
  rw [singlet ht hi G D]
  constructor
  · intro heq
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num

omit ht hi in
theorem neutrinoCharges :
    (∀ u e, Consistent (familyWithNeutrino u e) →
      (∀ t : ℝ, Complex.exp ((2 * neutrino e * t : ℝ) * Complex.I) = 1) →
      neutrino e = 0 ∧ u = 2/3 ∧ e = -1) ∧
    ∃ u e, Consistent (familyWithNeutrino u e) ∧ neutrino e ≠ 0 := by
  refine ⟨?_,1,-2,charged_deuterium.1,by norm_num [neutrino]⟩
  intro u e h hp
  have hh := phase_fixed (q := neutrino e) one_ne_zero (fun t => by rw [hp,one_mul])
  have he := (charges_with_right_handed_neutrino u e).mp h
  unfold neutrino at hh ⊢
  exact ⟨hh,by linarith,by linarith⟩

end
end FromAxioms.ChargeTests
