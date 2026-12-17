import FromAxioms.Hydrogen

/-!
# The upper bound from the full Cartesian moment recurrence

At each resonance n, the values with a + b + c + j = n-1 and j = 0 or 1
determine every moment. No angular separation of the unknown state is used.
The analytic derivation of the recurrence is in HydrogenMoments.md.
-/
noncomputable section
namespace FromAxioms.CoulombMoments

open Hydrogen MeasureTheory Schrodinger3

abbrev Table := ℕ → ℕ → ℕ → ℕ → ℂ

/-- j records the radial power, a,b,c the Cartesian powers. -/
def Coherent (M : Table) : Prop :=
  ∀ a b c j, M a b c (j+2) = M (a+2) b c j + M a (b+2) c j + M a b (c+2) j

/-- The right hand side from the Laplacian of the damped monomial. -/
def lower (M : Table) (a b c j : ℕ) : ℂ :=
  (j*(2*(a+b+c)+j+1) : ℕ) * M a b c (j-1) +
  (a*(a-1) : ℕ) * M (a-2) b c (j+1) +
  (b*(b-1) : ℕ) * M a (b-2) c (j+1) +
  (c*(c-1) : ℕ) * M a b (c-2) (j+1)

def Recurs (κ β : ℝ) (M : Table) : Prop :=
  ∀ a b c j, 2*((κ : ℂ)*↑(a+b+c+j+1 : ℕ)-β)*M a b c j = lower M a b c j

def read (n : ℕ) (M : Table) (i : Orbital n) : ℂ :=
  if i.2.val ≤ i.1.val then M i.2.val (i.1.val-i.2.val) (n-1-i.1.val) 0
  else M (i.2.val-i.1.val-1) (2*i.1.val-i.2.val) (n-1-i.1.val) 1

variable {M : Table} {κ β m γ : ℝ} {n : ℕ}

theorem zero_layer (hM : Coherent M) (h : ∀ i, read n M i = 0)
    (a b c j : ℕ) (hk : a+b+c+j+1 = n) : M a b c j = 0 := by
  induction j using Nat.twoStepInduction generalizing a b c with
  | zero =>
    have he := h ⟨⟨a+b, by omega⟩, ⟨a, by dsimp; omega⟩⟩
    simp only [read, show a ≤ a+b by omega, if_true, Nat.add_sub_cancel_left,
      show n-1-(a+b) = c by omega] at he
    exact he
  | one =>
    let d := a+b+1
    have he := h ⟨⟨d, by unfold d; omega⟩, ⟨d+1+a, by dsimp [d]; omega⟩⟩
    simp only [read, show ¬d+1+a ≤ d by omega, if_false,
      show d+1+a-d-1 = a by omega, show 2*d-(d+1+a) = b by unfold d; omega,
      show n-1-d = c by unfold d; omega] at he
    exact he
  | more j ih _ =>
    rw [hM, ih _ _ _ (by omega), ih _ _ _ (by omega), ih _ _ _ (by omega)]
    simp

theorem lower_zero (a b c j : ℕ)
    (h : ∀ a' b' c' j', a'+b'+c'+j' < a+b+c+j → M a' b' c' j' = 0) :
    lower M a b c j = 0 := by
  have rad : (j*(2*(a+b+c)+j+1) : ℕ) * M a b c (j-1) = 0 := by
    by_cases hj : j = 0
    · simp [hj]
    rw [h _ _ _ _ (by omega), mul_zero]
  have hx : (a*(a-1) : ℕ) * M (a-2) b c (j+1) = 0 := by
    by_cases ha : a ≤ 1
    · simp [show a-1 = 0 by omega]
    rw [h _ _ _ _ (by omega), mul_zero]
  have hy : (b*(b-1) : ℕ) * M a (b-2) c (j+1) = 0 := by
    by_cases hb : b ≤ 1
    · simp [show b-1 = 0 by omega]
    rw [h _ _ _ _ (by omega), mul_zero]
  have hz : (c*(c-1) : ℕ) * M a b (c-2) (j+1) = 0 := by
    by_cases hc : c ≤ 1
    · simp [show c-1 = 0 by omega]
    rw [h _ _ _ _ (by omega), mul_zero]
  simp only [lower, rad, hx, hy, hz, add_zero]

theorem vanishing (hr : Recurs κ β M)
    (he : ∀ a b c j, κ * (↑(a+b+c+j+1 : ℕ) : ℝ) = β → M a b c j = 0) :
    ∀ a b c j, M a b c j = 0 := by
  intro a b c j
  generalize hk : a+b+c+j = k
  induction k using Nat.strong_induction_on generalizing a b c j with
  | h k ih =>
    by_cases h : κ * (↑(a+b+c+j+1 : ℕ) : ℝ) = β
    · exact he _ _ _ _ h
    have hh : (κ : ℂ) * ↑(a+b+c+j+1 : ℕ) ≠ (β : ℂ) := by exact_mod_cast h
    have hl := lower_zero (M := M) a b c j (fun a' b' c' j' hlt =>
      ih _ (by rw [← hk]; exact hlt) a' b' c' j' rfl)
    exact (mul_eq_zero.mp ((hr a b c j).trans hl)).resolve_left
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hh))

theorem determined (hk : 0 < κ) (he : κ * (n : ℝ) = β) (hc : Coherent M)
    (hr : Recurs κ β M) (h : ∀ i, read n M i = 0) : ∀ a b c j, M a b c j = 0 := by
  refine vanishing hr fun a b c j eq => zero_layer hc h _ _ _ _ ?_
  exact_mod_cast mul_left_cancel₀ hk.ne' (eq.trans he.symm)

end FromAxioms.CoulombMoments
end

noncomputable section
namespace FromAxioms.CoulombMoments

open Hydrogen MeasureTheory Schrodinger3

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {κ β m γ : ℝ} {n : ℕ}

/-- No choice of basis or separation property is required of V.
    Its applications use damped polynomial moments as the linear forms. -/
structure MomentSystem (V : Type*) [AddCommGroup V] [Module ℂ V] (κ β : ℝ) where
  M : ℕ → ℕ → ℕ → ℕ → (V →ₗ[ℂ] ℂ)
  radial : ∀ v : V, Coherent (fun a b c j => M a b c j v)
  recurrence : ∀ v : V, Recurs κ β (fun a b c j => M a b c j v)
  separates : ∀ v : V, (∀ a b c, M a b c 0 v = 0) → v = 0

namespace MomentSystem

def data (sys : MomentSystem V κ β) (n : ℕ) : V →ₗ[ℂ] (Orbital n → ℂ) where
  toFun v := read n (fun a b c j => sys.M a b c j v)
  map_add' v w := by
    funext i
    simp only [read, Pi.add_apply]
    split <;> simp
  map_smul' t v := by
    funext i
    simp only [read, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem injective (sys : MomentSystem V κ β) (hk : 0 < κ) (he : κ * (n : ℝ) = β) :
    Function.Injective (sys.data n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  apply sys.separates v
  intro a b c
  exact determined hk he (sys.radial v) (sys.recurrence v) (fun i => congrFun hv i) a b c 0

theorem dimension (sys : MomentSystem V κ β) (hk : 0 < κ) (he : κ * (n : ℝ) = β) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ n^2 := by
  have hi := sys.injective hk he
  have hf := FiniteDimensional.of_injective (sys.data n) hi
  refine ⟨hf, ?_⟩
  simpa only [Module.finrank_pi, card_orbitals] using
    LinearMap.finrank_le_finrank_of_injective hi

theorem resonance (sys : MomentSystem V κ β) {v : V} (hv : v ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ κ * (n : ℝ) = β := by
  by_contra! h
  apply hv
  apply sys.separates v
  intro a b c
  exact vanishing (sys.recurrence v)
    (fun a b c j e => (h (a+b+c+j+1) (by omega) e).elim) a b c 0

end MomentSystem

/-- An identity used in the dilation argument. -/
theorem dilation {s A B : ℝ} (hs : s ≠ 1) (h : (s^2-1)*A = (s-1)*B) :
    (s+1)*A = B := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
  linear_combination h

end FromAxioms.CoulombMoments
end

noncomputable section
namespace FromAxioms.CoulombMoments
open Hydrogen MeasureTheory Schrodinger3
open SolidHarmonics
variable {m γ : ℝ} {n : ℕ}

abbrev Hilbert := Lp ℂ 2 (volume : Measure Space)

theorem continuous_wave (R : Shell m γ n) (i : Orbital n) : Continuous (wave R i) := by
  have hp := (solid (AngularData.basis i.1.val i.2)).continuous
  have hu := (R.valid i.1).smooth.continuous
  exact Complex.continuous_ofReal.comp (hp.mul (hu.comp continuous_norm))

theorem wave_mem (R : Shell m γ n) (i : Orbital n) : MemLp (wave R i) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (continuous_wave R i).aestronglyMeasurable).mpr
    (finite_mass R i)

def state (R : Shell m γ n) (i : Orbital n) : Hilbert := (wave_mem R i).toLp _

theorem state_independent (R : Shell m γ n) (hm : 0 < m) (hγ : 0 < γ) :
    LinearIndependent ℂ (state R) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp (independent R hm hγ) c
  have he : Continuous (∑ i, c i • wave R i) := by
    rw [show (∑ i, c i • wave R i) = (fun x => ∑ i, c i • wave R i x) by
      funext x; simp only [Finset.sum_apply, Pi.smul_apply]]
    exact continuous_finsetSum _ (fun i _ => (continuous_wave R i).const_smul (c i))
  apply (Continuous.ae_eq_iff_eq volume he continuous_const).mp
  have hs : (∑ i, c i • wave R i) =ᵐ[volume]
      (∑ i, c i • state R i : Hilbert) := by
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm
    have hi (i : Orbital n) : c i • wave R i =ᵐ[volume] ⇑(c i • state R i) := by
      filter_upwards [(wave_mem R i).coeFn_toLp, Lp.coeFn_smul (c i) (state R i)]
        with x hx hx'
      change state R i x = wave R i x at hx
      simp only [hx', Pi.smul_apply, hx]
    filter_upwards [ae_all_iff.mpr hi] with x hx
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => hx i)
  rw [hc] at hs
  exact hs.trans (Lp.coeFn_zero _ _ _)

theorem dimension_L2 (R : Shell m γ n) (hm : 0 < m) (hγ : 0 < γ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (state R))) = n^2 := by
  rw [finrank_span_eq_card (state_independent R hm hγ), card_orbitals]

theorem full_span (R : Shell m γ n) (hm : 0 < m) (hγ : 0 < γ)
    {κ : ℝ} (hk : 0 < κ) (he : κ * (n : ℝ) = m*γ)
    (V : Submodule ℂ Hilbert) (system : MomentSystem V κ (m*γ))
    (hin : ∀ i, state R i ∈ V) :
    V = Submodule.span ℂ (Set.range (state R)) ∧ Module.finrank ℂ V = n^2 := by
  obtain ⟨hf, hdim⟩ := system.dimension hk he
  let : FiniteDimensional ℂ V := hf
  have hle : Submodule.span ℂ (Set.range (state R)) ≤ V :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hin)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rwa [dimension_L2 R hm hγ])
  exact ⟨heq.symm, by rw [← heq, dimension_L2 R hm hγ]⟩

end FromAxioms.CoulombMoments
end
