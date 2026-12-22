import math.UnsolvedTargets

/-!
# Charge windows and their entropy

Reformulate U31 using actual finite sets of basis states and exponential
bounds. The outer limit concerns all sufficiently small, fixed radii.
The threshold in rank may depend on that radius.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

def entropy := π * √7 / 2

theorem entropy_pos : 0 < entropy := by unfold entropy; positivity

theorem balanced :
    (3/4:ℝ)^3 + (5/4)^2/2 = (3*(3/4)+1/2)*(3*(3/4)^2-5/4) ∧
    2*π*√(3*(3/4)^2-5/4) = entropy := by
  constructor
  · norm_num
  have e : √(3*(3/4)^2-5/4) = √7/4 := by
    rw [show (3:ℝ)*(3/4)^2-5/4 = 7/16 by norm_num,sqrt_div (by norm_num)]
    norm_num
  rw [e,entropy]
  ring

def growth (S : ℝ) (N : ℕ) := exp (S * (N:ℝ)^2)

theorem growth_pos (S : ℝ) (N : ℕ) : 0 < growth S N := exp_pos _

theorem growth_le {S T : ℝ} (a : S ≤ T) (N : ℕ) : growth S N ≤ growth T N :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right a (sq_nonneg _))

theorem growth_add (a b : ℝ) (N : ℕ) : growth (a+b) N = growth a N * growth b N := by
  rw [growth,add_mul,exp_add,growth,growth]

theorem growth_test {N : ℕ} {ε : ℝ} {m : ℕ} (n : 0 < N) :
    (0 < m ∧ |log (m:ℝ)/(N:ℝ)^2 - entropy| < ε) ↔
      growth (entropy-ε) N < m ∧ (m:ℝ) < growth (entropy+ε) N := by
  have e : 0 < (N:ℝ)^2 := by positivity
  constructor
  · rintro ⟨p,h⟩
    have q : 0 < (m:ℝ) := by positivity
    obtain ⟨u,v⟩ := abs_lt.mp h
    exact ⟨(lt_log_iff_exp_lt q).mp ((lt_div_iff₀ e).mp (by linarith only [u])),
      (log_lt_iff_lt_exp q).mp ((div_lt_iff₀ e).mp (by linarith only [v]))⟩
  rintro ⟨u,v⟩
  have q := (growth_pos _ _).trans u
  have a := (lt_div_iff₀ e).mpr ((lt_log_iff_exp_lt q).mpr u)
  have b := (div_lt_iff₀ e).mpr ((log_lt_iff_lt_exp q).mpr v)
  exact ⟨by exact_mod_cast q,abs_lt.mpr ⟨by linarith only [a],by linarith only [b]⟩⟩

variable {B : ℕ → Type*} (Q : ∀ N, B N → QuantumNumbers)

abbrev States (N : ℕ) (δ : ℝ) := {v // window N δ (Q N v)}

def localFinite := ∀ N, 2 ≤ N → ∀ δ : ℝ, 0 < δ → Finite (States Q N δ)

def count (N : ℕ) (δ : ℝ) := Nat.card (States Q N δ)

def law (c : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ δ ∈ Ioo (0:ℝ) d,
    ∀ᶠ N in atTop, growth (entropy-ε) N < c N δ ∧ c N δ < growth (entropy+ε) N

theorem counting : adsBlackHoleDegeneracy Q ↔
    localFinite Q ∧ law (fun N δ => (count Q N δ:ℝ)) := by
  constructor
  · rintro ⟨c,f,l⟩
    refine ⟨fun N n δ a => Finite.of_equiv _ (f N n δ a).some.symm,?_⟩
    intro ε e
    obtain ⟨d,r,p⟩ := l ε e
    refine ⟨d,r,fun δ u => ?_⟩
    filter_upwards [eventually_ge_atTop 2,p δ u] with N n h
    rw [count,Nat.card_eq_of_equiv_fin (f N n δ u.1).some]
    exact (growth_test (by omega)).mp h
  rintro ⟨f,l⟩
  refine ⟨count Q,?_,?_⟩
  · intro N n δ r
    have := f N n δ r
    let _ := Fintype.ofFinite (States Q N δ)
    rw [count,Nat.card_eq_fintype_card]
    exact ⟨Fintype.equivFin _⟩
  intro ε e
  obtain ⟨d,r,p⟩ := l ε e
  refine ⟨d,r,fun δ u => ?_⟩
  filter_upwards [eventually_ge_atTop 2,p δ u] with N n h
  exact (growth_test (by omega)).mpr h

variable {Q} {N : ℕ} {δ d : ℝ}

theorem wider (h : δ ≤ d) {q : QuantumNumbers} (p : window N δ q) :
    window N d q := fun i => (p i).trans h

def members (f : localFinite Q) (n : 2 ≤ N) (u : 0 < δ) : Finset (B N) :=
  let _ := f N n δ u
  let _ := Fintype.ofFinite (States Q N δ)
  Finset.univ.map (Function.Embedding.subtype (fun v => window N δ (Q N v)))

@[simp] theorem mem_members (f : localFinite Q) (n : 2 ≤ N) (u : 0 < δ) (v : B N) :
    v ∈ members f n u ↔ window N δ (Q N v) := by
  simp [members]

theorem card_members (f : localFinite Q) (n : 2 ≤ N) (u : 0 < δ) :
    (members f n u).card = count Q N δ := by
  have := f N n δ u
  let _ := Fintype.ofFinite (States Q N δ)
  rw [members,Finset.card_map,Finset.card_univ,count,Nat.card_eq_fintype_card]

end
end Theory.ChargeGrowth
