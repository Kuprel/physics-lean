import FromAxioms.Forces

/-!
# Residual gauge freedom of gravitational waves

At a null wave vector the harmonic condition leaves the entire
four-component gauge vector free. There is a unique way to set the
time row to zero. This also sets the trace and divergence to zero.
-/
namespace FromAxioms.ResidualGauge
noncomputable section
open Forces

abbrev Vector := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → ℝ
def Sym (h : Tensor) := ∀ i j, h i j = h j i
def harmonic (k : Vector) (h : Tensor) (j : Fin 4) := contract k h j - k j * tr h / 2

theorem shift (k : Vector) (h : Tensor) (ξ : Vector) (j : Fin 4) :
    harmonic k (h - pureGauge k ξ) j = harmonic k h j - ksq k * ξ j := by
  simp only [harmonic, contract, tr, Pi.sub_apply, pureGauge, ksq, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ricci_symbol {h : Tensor} (hs : Sym h) (k : Vector) (i j : Fin 4) :
    2 * ricci k h i j = ksq k * h i j - pureGauge k (harmonic k h) i j := by
  simp only [ricci, riemann, harmonic, contract, tr, pureGauge, ksq, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [hs i l]
  ring

variable {k : Vector} {h : Tensor}

theorem time_ne (hk : k ≠ 0) (hn : ksq k = 0) : k 0 ≠ 0 := by
  intro he
  simp only [ksq, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, he] at hn
  apply hk
  have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 2), sq_nonneg (k 3)]
  have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 3)]
  have h3 : k 3 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2)]
  funext i
  fin_cases i <;> assumption

theorem gauge_injective (ht : k 0 ≠ 0) {ξ ζ : Vector}
    (he : pureGauge k ξ 0 = pureGauge k ζ 0) : ξ = ζ := by
  have e (i) := congrFun he i
  simp only [pureGauge] at e
  have h0 : ξ 0 = ζ 0 := mul_left_cancel₀ ht (by linarith [e 0] : k 0 * ξ 0 = k 0 * ζ 0)
  funext i
  exact mul_left_cancel₀ ht (by rw [h0] at e; linarith [e i] : k 0 * ξ i = k 0 * ζ i)

theorem vacuum (hk : k ≠ 0) (hn : ksq k = 0) (hs : Sym h) :
    einstein k h = 0 ↔ harmonic k h = 0 := by
  constructor
  · intro hv
    have hr := ricci_eq_zero_of_vacuum k h (fun i j => congrFun (congrFun hv i) j)
    apply gauge_injective (time_ne hk hn)
    funext j
    have he := ricci_symbol hs k 0 j
    rw [hr, hn] at he
    rw [show pureGauge k 0 0 j = 0 by simp [pureGauge]]
    linarith
  · intro hg
    have hr (i j) : ricci k h i j = 0 := by
      have he := ricci_symbol hs k i j
      simp [hn, hg, pureGauge] at he
      exact he
    funext i j
    simp [einstein, scalar, hr]

structure TT (k : Vector) (h : Tensor) : Prop where
  sym : Sym h
  temporal : h 0 = 0
  transverse : contract k h = 0
  traceless : tr h = 0

def parameter (k : Vector) (h : Tensor) : Vector :=
  fun i => (h 0 i - k i * (h 0 0 / (2 * k 0))) / k 0

def representative (k : Vector) (h : Tensor) := h - pureGauge k (parameter k h)

theorem temporal (ht : k 0 ≠ 0) (h : Tensor) : representative k h 0 = 0 := by
  funext i
  simp only [representative, Pi.sub_apply, pureGauge, parameter, Pi.zero_apply]
  field_simp
  ring

theorem transverse_traceless (hk : k ≠ 0) (hn : ksq k = 0) (hs : Sym h)
    (hv : einstein k h = 0) : TT k (representative k h) := by
  have ht := time_ne hk hn
  have hz := temporal ht h
  have sy : Sym (representative k h) := by
    intro i j
    simp only [representative, Pi.sub_apply, pureGauge, hs i j, add_comm]
  have hg (j) : contract k (representative k h) j - k j * tr (representative k h) / 2 = 0 := by
    change harmonic k (h - pureGauge k (parameter k h)) j = 0
    rw [shift, (vacuum hk hn hs).mp hv, hn]
    simp
  have hc : contract k (representative k h) 0 = 0 := by
    simp [contract, fun i => sy i 0, hz]
  have htr : tr (representative k h) = 0 :=
    (mul_eq_zero.mp (by linarith [hg 0] : k 0 * tr (representative k h) = 0)).resolve_left ht
  refine ⟨sy, hz, ?_, htr⟩
  funext j
  simpa [htr] using hg j

theorem fixes {H : Tensor} (ht : k 0 ≠ 0) (hz : H 0 = 0) (ξ : Vector)
    (he : h = H + pureGauge k ξ) : representative k h = H := by
  have ha : parameter k h = ξ := by
    apply gauge_injective ht
    funext j
    have e := congrFun (temporal ht h) j
    simp only [representative, Pi.sub_apply, Pi.zero_apply] at e
    rw [← sub_eq_zero.mp e, he]
    simp [hz]
  rw [representative, ha, he, add_sub_cancel_right]

/-- Every solution has exactly one TT tensor in its gauge orbit. -/
theorem unique (hk : k ≠ 0) (hn : ksq k = 0) (hs : Sym h) (hv : einstein k h = 0) :
    ∃! H, TT k H ∧ ∃ ξ, h = H + pureGauge k ξ := by
  refine ⟨representative k h, ⟨transverse_traceless hk hn hs hv,
    parameter k h, (sub_add_cancel _ _).symm⟩, ?_⟩
  rintro H ⟨hH, ξ, he⟩
  exact (fixes (time_ne hk hn) hH.temporal ξ he).symm

def Equivalent (k : Vector) (h g : Tensor) := ∃ ξ, h = g + pureGauge k ξ

theorem class_iff (ht : k 0 ≠ 0) (h g : Tensor) :
    Equivalent k h g ↔ representative k h = representative k g := by
  constructor
  · rintro ⟨ξ,rfl⟩
    apply fixes ht (temporal ht g) (ξ + parameter k g)
    funext i j
    simp only [representative, Pi.add_apply, Pi.sub_apply, pureGauge]
    ring
  · intro he
    refine ⟨parameter k h - parameter k g, ?_⟩
    funext i j
    have hh := congrFun (congrFun he i) j
    simp only [representative, Pi.add_apply, Pi.sub_apply, pureGauge] at hh ⊢
    linarith

theorem TT.vacuum (hk : k ≠ 0) (hn : ksq k = 0) (ht : TT k h) : einstein k h = 0 := by
  apply (ResidualGauge.vacuum hk hn ht.sym).mpr
  funext j
  simp [harmonic, ht.transverse, ht.traceless]

end
end FromAxioms.ResidualGauge
