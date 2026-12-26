import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! Prime slicing over an arbitrary coprime cyclotomic grid.
The proof uses the Chinese remainder theorem and finite Fourier inversion. -/
noncomputable section
namespace Theory.CyclotomicGrid

open Polynomial Finset

variable {p m : ℕ} {z : ℂ}

theorem mod_power {a b : ℕ} (hz : IsPrimitiveRoot z p) (h : a ≡ b [MOD p]) :
    z^a = z^b := by
  rw [← pow_mod_orderOf z a, ← pow_mod_orderOf z b, ← hz.eq_orderOf]
  exact congrArg (fun i => z^i) h

theorem conjugate_zero {q u : ℕ} (hq : 0 < q) (hz : IsPrimitiveRoot z q)
    (hu : u.Coprime q) {P : ℤ[X]} (he : aeval z P = 0) : aeval (z^u) P = 0 := by
  have hd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hq) he
  rw [← cyclotomic_eq_minpoly hz hq,
    cyclotomic_eq_minpoly (hz.pow_of_coprime u hu) hq] at hd
  obtain ⟨Q,rfl⟩ := hd
  rw [map_mul, minpoly.aeval, zero_mul]

def encode (p m : ℕ) (P : ℕ → ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range p, (P i).comp (X^p) * (X^m)^i

theorem encode_value (p m : ℕ) (P : ℕ → ℤ[X]) (z : ℂ) :
    aeval z (encode p m P) =
      ∑ i ∈ range p, aeval (z^p) (P i) * (z^m)^i := by
  simp only [encode, map_sum, map_mul, aeval_comp, map_pow, aeval_X]

theorem all_modes (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m)
    (hz : IsPrimitiveRoot z (p*m)) (P : ℕ → ℤ[X])
    (h : (∑ i ∈ range p, aeval (z^p) (P i) * (z^m)^i) = 0)
    (j : ℕ) (hj : j < p) (hne : j ≠ 0) :
    (∑ i ∈ range p, aeval (z^p) (P i) * ((z^m)^j)^i) = 0 := by
  obtain ⟨u,hu,hu'⟩ := Nat.chineseRemainder hcop j 1
  have hu₁ : u.Coprime p := by
    rw [Nat.coprime_iff_gcd_eq_one, hu.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hj)).symm
  have hu₂ : u.Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one, hu'.gcd_eq]
    simp
  have hpm := Nat.mul_pos hp.pos hm
  have hα : (z^u)^p = z^p := by
    rw [← pow_mul, mul_comm u, pow_mul, mod_power (hz.pow hpm rfl) hu', pow_one]
  have hβ : (z^u)^m = (z^m)^j := by
    rw [← pow_mul, mul_comm u, pow_mul, mod_power (hz.pow hpm (mul_comm p m)) hu]
  rw [← encode_value] at h
  have he := conjugate_zero hpm hz (hu₁.mul_right hu₂) h
  rwa [encode_value, hα, hβ] at he

theorem delta (hp : 0 < p) (hz : IsPrimitiveRoot z p) {i j : ℕ} (hi : i < p) (hj : j < p) :
    (∑ k ∈ range p, (z^i / z^j)^k) = if i = j then (p : ℂ) else 0 := by
  have hne := hz.ne_zero hp.ne'
  split_ifs with h
  · subst j
    simp [div_self (pow_ne_zero i hne)]
  have h₁ : z^i / z^j ≠ 1 :=
    fun e => h (hz.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero _ hne)).mp e))
  have h₂ : (z^i / z^j)^p = 1 := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm i p, mul_comm j p, pow_mul, pow_mul,
      hz.pow_eq_one, one_pow, one_pow, div_one]
  have he := geom_sum_mul (z^i / z^j) p
  rw [h₂, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h₁)

theorem constant_of_modes (hp : 0 < p) (hz : IsPrimitiveRoot z p) (f : ℕ → ℂ)
    (h : ∀ k, k < p → k ≠ 0 → (∑ i ∈ range p, f i * (z^k)^i) = 0)
    (j : ℕ) (hj : j < p) :
    (∑ i ∈ range p, f i) = f j * p := by
  calc
    _ = ∑ k ∈ range p, (∑ i ∈ range p, f i * (z^k)^i) / (z^j)^k := by
      symm
      rw [Finset.sum_eq_single_of_mem 0 (mem_range.mpr hp)]
      · simp
      · intro k hk hne
        rw [h k (mem_range.mp hk) hne, zero_div]
    _ = ∑ i ∈ range p, f i * ∑ k ∈ range p, (z^i/z^j)^k := by
      simp only [Finset.sum_div, Finset.mul_sum, div_pow, mul_div_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm k i, pow_mul]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
      · rw [delta hp hz hj hj, ite_eq_left rfl]
      · intro i hi hne
        rw [delta hp hz (mem_range.mp hi) hj, ite_eq_right hne, mul_zero]

theorem slice_iff (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m)
    (hz : IsPrimitiveRoot z (p*m)) (P : ℕ → ℤ[X]) :
    (∑ i ∈ range p, aeval (z^p) (P i) * (z^m)^i) = 0 ↔
      ∀ i, i < p → aeval (z^p) (P i) = aeval (z^p) (P 0) := by
  have ha : IsPrimitiveRoot (z^m) p := hz.pow (Nat.mul_pos hp.pos hm) (mul_comm _ _)
  constructor
  · intro h i hi
    have hf := constant_of_modes hp.pos ha (fun r => aeval (z^p) (P r))
      (all_modes hp hm hcop hz P h)
    apply mul_right_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
    exact (hf i hi).symm.trans (hf 0 hp.pos)
  · intro h
    rw [Finset.sum_congr rfl (g := fun i => aeval (z^p) (P 0) * (z^m)^i)
      (fun i hi => by rw [h i (mem_range.mp hi)]), ← Finset.mul_sum,
      ha.geom_sum_eq_zero hp.one_lt, mul_zero]

end Theory.CyclotomicGrid
end

noncomputable section
namespace Theory.CyclotomicGrid
open Finset Polynomial
variable {h D : ℕ} {z : ℂ}

theorem shift_coprime (hs : ∀ p : ℕ, p.Prime → p ∣ h → p ∣ D) (k : ℕ) :
    (1+D*k).Coprime (h*D) := by
  refine Nat.coprime_of_dvd' ?_
  intro p hp h₁ h₂
  have hd : p ∣ D := (hp.dvd_mul.mp h₂).elim (hs p hp) id
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd k)).mpr h₁

/-- The part of the kernel on distinct residues modulo h splits as a
    direct sum if D contains every prime factor of the root order.
    For odd q use D = rad(q), for even q use D = 2 rad(oddPart q). -/
theorem residue_iff (hh : 0 < h) (hd : 0 < D)
    (hs : ∀ p : ℕ, p.Prime → p ∣ h → p ∣ D) (hz : IsPrimitiveRoot z (h*D))
    (P : ℕ → ℤ[X]) :
    (∑ j ∈ range h, aeval (z^h) (P j) * z^j) = 0 ↔
       ∀ j, j < h → aeval (z^h) (P j) = 0 := by
  have hpos := Nat.mul_pos hh hd
  have hz' : IsPrimitiveRoot (z^D) h := hz.pow hpos (mul_comm _ _)
  constructor
  · intro he
    let f := fun j => aeval (z^h) (P j) * z^j
    have hv (k : ℕ) : (∑ j ∈ range h, f j * ((z^D)^k)^j) = 0 := by
      have h₀ : aeval z (encode h 1 P) = 0 := by
        rw [encode_value,pow_one]
        exact he
      have ht := conjugate_zero hpos hz (shift_coprime hs k) h₀
      have ha : (z^(1+D*k))^h = z^h := by
        rw [pow_add, pow_one, mul_pow, ← pow_mul, show D*k*h = h*D*k by ring,
          pow_mul, hz.pow_eq_one, one_pow, mul_one]
      rw [encode_value, ha, pow_one, pow_add, pow_one, pow_mul] at ht
      simpa only [f, mul_pow, mul_assoc] using ht
    intro j hj
    have heq := constant_of_modes hh hz' f (fun k _ _ => hv k) j hj
    have hz0 : (∑ i ∈ range h, f i) = 0 := he
    rw [hz0] at heq
    have hf := (mul_eq_zero.mp heq.symm).resolve_right (show (h : ℂ) ≠ 0 by exact_mod_cast hh.ne')
    exact (mul_eq_zero.mp hf).resolve_right (pow_ne_zero j (hz.ne_zero hpos.ne'))
  · intro he
    exact Finset.sum_eq_zero (fun i hi => by rw [he _ (mem_range.mp hi), zero_mul])

end Theory.CyclotomicGrid
end

noncomputable section
namespace Theory.CyclotomicGrid
open Polynomial Finset
variable {p m : ℕ} {z : ℂ}

def weight (m : ℕ) (a : ℕ → ℤ) := ∑ j ∈ range m, (a j).natAbs

def row (m : ℕ) (a : ℕ → ℤ) : ℤ[X] :=
  ∑ j ∈ range m, C (a j) * X^j

theorem weight_zero (a : ℕ → ℤ) (hw : weight m a = 0) : row m a = 0 := by
  unfold row
  apply Finset.sum_eq_zero
  intro j hj
  have h : (a j).natAbs = 0 := Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Nat.zero_le (a i).natAbs) |>.mp hw j hj
  simp [Int.natAbs_eq_zero.mp h]

theorem singleton (a : ℕ → ℤ) (hw : weight m a = 1) :
    ∃ j < m, row m a = X^j ∨ row m a = -(X^j) := by
  have hn : ∃ j ∈ range m, a j ≠ 0 := by
    by_contra! h
    have he : weight m a = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    omega
  obtain ⟨j,hj,h⟩ := hn
  have hp := Int.natAbs_pos.mpr h
  have he := Finset.sum_erase_add (range m) (fun i => (a i).natAbs) hj
  rw [show (∑ i ∈ range m, (a i).natAbs) = 1 from hw] at he
  have hzero : ∑ i ∈ (range m).erase j, (a i).natAbs = 0 := by omega
  refine ⟨j, mem_range.mp hj, ?_⟩
  unfold row
  rw [Finset.sum_eq_single_of_mem j hj]
  · rcases (show a j = 1 ∨ a j = -1 by omega) with h'|h' <;> simp [h']
  · intro i hi hne
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (a k).natAbs)).mp
      hzero i (mem_erase.mpr ⟨hne,hi⟩)
    simp [Int.natAbs_eq_zero.mp h0]

theorem sparse_row (w : ℕ → ℕ) (k : ℕ) (h : (∑ i ∈ range p, w i) < p*k) :
    ∃ i < p, w i < k := by
  by_contra! he
  have hle : (∑ _i ∈ range p, k) ≤ ∑ i ∈ range p, w i :=
    Finset.sum_le_sum (fun i hi => he i (mem_range.mp hi))
  simp only [sum_const,card_range,smul_eq_mul] at hle
  omega

end Theory.CyclotomicGrid
end
