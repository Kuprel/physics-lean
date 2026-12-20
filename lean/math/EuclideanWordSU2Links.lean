import math.EuclideanWordSU2Haar

/-!
# Wilson's SU(2) theory on a spatial circle of several links

Take gauge group SU(2), the unit quaternions, on a spatial circle with `L` links and `L` vertices,
with Wilson's action in the defining representation `z + w j ↦ [[z, w], [-w̄, z̄]]`. Row 7e integrates
the temporal links, so its transfer kernel averages Wilson's plaquette weights over the temporal
gauge transformations, and it uses the invariant measure on the spatial links.

A gauge transformation conjugates the holonomy, the ordered product of the link variables around
the circle, so every character `U_j (Re hol)` of the holonomy is gauge invariant. The average of a
character against the plaquette weights can be done one link at a time: each link multiplies the
character by `c β (j+1)/(π β)` (row 7j's `weight_char`). The characters are therefore
eigenfunctions of Wilson's transfer operator, with normalized eigenvalues `s β j ^ L`, where
`s β j = I_{j+1}(β)/I_1(β)`. A Wilson loop in the defining representation, with strength `cos x`,
moves the spin `j/2` up or down by one half (the Chebyshev recursion).

Since the holonomy of independent invariant links is itself invariant, the characters are
orthonormal. They give an isometry from the flux space of row 7f's SU(2) model into the
square-integrable functions of the links, carrying vacuum to vacuum, transfer operator to transfer
operator and probe to probe. Wilson's SU(2) tables are therefore those of row 7f's `su2 β hβ L`, a
model that row 7f wrote down with the Bessel ratios without deriving them. With `n` transfer steps
per letter they converge to the continuum SU(2) theory when `L n/β → τ`, with the area law
`1/4 + e^{-3τ} cos x cos y/16`.
-/

namespace Theory.EuclideanWord.SU2Links
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Kernel Flux CyclicDictionary SU2Haar
open scoped InnerProductSpace ComplexConjugate Real Quaternion Matrix

local notation "ℓ[" T "]" => ContinuousMap.toLp (E := ℂ) 2 (WilsonTransfer.Step.μ T) ℂ

/-! ## The holonomy -/

/-- The holonomy: the ordered product of the link variables around the circle. -/
def hol {n : ℕ} (y : Fin n → SU2) : SU2 := (List.ofFn y).prod

theorem hol_zero (y : Fin 0 → SU2) : hol y = 1 := by
  rw [hol, List.ofFn_zero, List.prod_nil]

theorem hol_succ {n : ℕ} (y : Fin (n + 1) → SU2) : hol y = y 0 * hol fun i => y i.succ := by
  simp only [hol, List.ofFn_succ, List.prod_cons]

theorem hol_cons {n : ℕ} (a : SU2) (y : Fin n → SU2) :
    hol (Fin.cons a y : Fin (n + 1) → SU2) = a * hol y := by
  rw [hol_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]

theorem hol_cont (n : ℕ) : Continuous (hol : (Fin n → SU2) → SU2) := by
  have e : (hol : (Fin n → SU2) → SU2) = fun y => ((List.finRange n).map fun i => y i).prod := by
    funext y
    rw [hol, List.ofFn_eq_map]
  rw [e]
  exact continuous_list_prod _ fun i _ => continuous_apply i

/-- The product of `w e · y e · (w (e+1))⁻¹` along a path telescopes. -/
theorem tele {G : Type*} [Group G] : ∀ (n : ℕ) (w : Fin (n + 1) → G) (y : Fin n → G),
    (List.ofFn fun e => w e.castSucc * y e * (w e.succ)⁻¹).prod =
      w 0 * (List.ofFn y).prod * (w (Fin.last n))⁻¹
  | 0, w, y => by
    simp only [List.ofFn_zero, List.prod_nil, mul_one]
    rw [show Fin.last 0 = 0 from rfl, mul_inv_cancel]
  | n + 1, w, y => by
    have ih := tele n (fun i => w i.succ) (fun e => y e.succ)
    simp only [Fin.succ_castSucc] at ih
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ (f := y), List.prod_cons,
      Fin.castSucc_zero, show (Fin.last n).succ = Fin.last (n + 1) from rfl]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Link `e` runs from vertex `e` to vertex `e + 1`. -/
abbrev tgt (L : ℕ) : Fin L → Fin L := ⇑(finRotate L)

/-- **A gauge transformation conjugates the holonomy** by its value at the base vertex. -/
theorem hol_gauge (n : ℕ) (v y : Fin (n + 1) → SU2) :
    hol (WilsonTransfer.gauge id (tgt (n + 1)) v y) = v 0 * hol y * (v 0)⁻¹ := by
  set w : Fin (n + 2) → SU2 := Fin.snoc (α := fun _ => SU2) v (v 0)
  have h1 : ∀ e : Fin (n + 1), w e.castSucc = v e := fun e => Fin.snoc_castSucc ..
  have h2 : ∀ e : Fin (n + 1), w e.succ = v (finRotate (n + 1) e) := by
    intro e
    induction e using Fin.lastCases with
    | last =>
      rw [finRotate_last, show (Fin.last n).succ = Fin.last (n + 1) from rfl]
      exact Fin.snoc_last ..
    | cast i =>
      rw [Fin.succ_castSucc, h1, finRotate_apply, Fin.coeSucc_eq_succ]
  have h3 : WilsonTransfer.gauge id (tgt (n + 1)) v y =
      fun e => w e.castSucc * y e * (w e.succ)⁻¹ := by
    funext e
    show v e * y e * (v (finRotate (n + 1) e))⁻¹ = _
    rw [h1, h2]
  have h0 : w 0 = v 0 := h1 0
  have hl : w (Fin.last (n + 1)) = v 0 := Fin.snoc_last ..
  rw [hol, hol, h3, tele (n + 1) w y, h0, hl]

theorem re_comm (a b : SU2) : ((a * b : SU2) : ℍ).re = ((b * a : SU2) : ℍ).re := by
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, Quaternion.re_mul, Quaternion.re_mul]
  ring

theorem re_conj (a b : SU2) : ((a * b * a⁻¹ : SU2) : ℍ).re = ((b : SU2) : ℍ).re := by
  rw [re_comm, inv_mul_cancel_left]

/-- The trace of the holonomy is gauge invariant. -/
theorem hol_re_gauge : ∀ {L : ℕ} (v y : Fin L → SU2),
    ((hol (WilsonTransfer.gauge id (tgt L) v y) : SU2) : ℍ).re = ((hol y : SU2) : ℍ).re
  | 0, v, y => by rw [hol_zero, hol_zero]
  | n + 1, v, y => by rw [hol_gauge, re_conj]

theorem abs_re_le (x : SU2) : |(x : ℍ).re| ≤ 1 := by
  rw [re_eq_inner]
  have h := abs_real_inner_le_norm (x : ℍ) (1 : ℍ)
  rwa [norm_su2, norm_one, mul_one] at h

/-! ## The defining representation -/

theorem zd_cont : Continuous zd := by
  rw [show zd = fun q : ℍ => (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I from funext zd_eq]
  have h1 := Quaternion.continuous_imJ
  have h2 := Quaternion.continuous_imK
  fun_prop

theorem zc_mul (p q : ℍ) : zc (p * q) = zc p * zc q - zd p * conj (zd q) := by
  apply Complex.ext <;> simp [zc, zd, Quaternion.re_mul, Quaternion.imI_mul] <;> ring

theorem zd_mul (p q : ℍ) : zd (p * q) = zc p * zd q + zd p * conj (zc q) := by
  apply Complex.ext <;> simp [zc, zd, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- The defining representation of SU(2): `z + w j ↦ [[z, w], [-w̄, z̄]]`. -/
def repM (q : ℍ) : Matrix (Fin 2) (Fin 2) ℂ := !![zc q, zd q; -conj (zd q), conj (zc q)]

theorem repM_one : repM 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [repM, zc, zd, Complex.ext_iff]

theorem repM_mul (p q : ℍ) : repM (p * q) = repM p * repM q := by
  rw [repM, repM, repM, Matrix.mul_fin_two, zc_mul, zd_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem repM_star (q : ℍ) : repM (star q) = (repM q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [repM, zc, zd, Complex.ext_iff]

theorem repM_cont : Continuous repM := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous fun q => conj (zc q) := Complex.continuous_conj.comp zc_cont
  have h2 : Continuous fun q => -conj (zd q) := (Complex.continuous_conj.comp zd_cont).neg
  fin_cases i <;> fin_cases j
  · exact zc_cont
  · exact zd_cont
  · exact h2
  · exact h1

/-- The defining representation as a homomorphism. -/
def rep : SU2 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := repM x
  map_one' := by
    show repM ((1 : SU2) : ℍ) = 1
    rw [Metric.unitSphere.coe_one, repM_one]
  map_mul' x y := by
    show repM ((x * y : SU2) : ℍ) = repM x * repM y
    rw [Metric.unitSphere.coe_mul, repM_mul]

/-- SU(2) as a gauge group for Wilson's action, in its defining representation. -/
def su2Colour : WilsonTransfer.Colour SU2 (Fin 2) where
  ρ := rep
  cont := repM_cont.comp continuous_subtype_val
  unitary x := by
    show repM ((x⁻¹ : SU2) : ℍ) = (repM x)ᴴ
    rw [Metric.unitSphere.coe_inv, inv_eq_star, repM_star]

/-- Half the trace in the defining representation is the real part. -/
theorem trace_eq (x : SU2) : su2Colour.trace x = (x : ℍ).re := by
  have h : (su2Colour.ρ x).trace = zc x + conj (zc x) := by
    show (repM x).trace = _
    rw [Matrix.trace_fin_two]
    rfl
  rw [WilsonTransfer.Colour.trace, h, Complex.add_re, Complex.conj_re, Fintype.card_fin]
  show ((x : ℍ).re + (x : ℍ).re) / ((2 : ℕ) : ℝ) = (x : ℍ).re
  push_cast
  ring

/-! ## Wilson's kernel factors over the links -/

variable (L : ℕ)

/-- The invariant measure on the spatial links. -/
abbrev links : Measure (Fin L → SU2) := Measure.pi fun _ => haarS

instance links_left : (links L).IsMulLeftInvariant := Measure.pi.isMulLeftInvariant _

instance links_right : (links L).IsMulRightInvariant := Measure.pi.isMulRightInvariant _

/-- Split off the first link. -/
theorem links_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (F : (Fin (n + 1) → SU2) → E) (hF : Continuous F) :
    ∫ y, F y ∂links (n + 1) = ∫ a, ∫ y, F (Fin.cons a y) ∂links n ∂haarS := by
  have hp := MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => haarS) 0)
  have e : ∀ p : SU2 × (Fin n → SU2),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU2) 0).symm p =
        (Fin.cons p.1 p.2 : Fin (n + 1) → SU2) :=
    fun p => Fin.insertNth_zero' p.1 p.2
  rw [← hp.integral_comp' F]
  simp_rw [e]
  exact integral_prod _ ((hF.comp (continuous_fst.finCons continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- Wilson's kernel between two time slices, in temporal gauge, is the product of the plaquette
weights. -/
theorem kernel_prod (β : ℝ) (x y : Fin L → SU2) :
    su2Colour.kernel β x y = ∏ e, wt β (x e * (y e)⁻¹) := by
  unfold wt
  rw [WilsonTransfer.Colour.kernel, WilsonTransfer.Colour.interaction, ← Real.exp_sum]
  congr 1
  simp only [trace_eq, Fintype.card_fin, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.mul_sum, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- One link: the weight against a character of the holonomy with the link inserted. -/
theorem one_link {β : ℝ} (hβ : 0 < β) (j : ℕ) (b A C : SU2) :
    ∫ a, wt β (b * a⁻¹) * cheb j ((A * a * C : SU2) : ℍ).re ∂haarS =
      lam β j * cheb j ((A * b * C : SU2) : ℍ).re := by
  have e1 : ∀ a : SU2, wt β (b * a⁻¹) * cheb j ((A * a * C : SU2) : ℍ).re =
      wt β ((b * (C * A)) * (a * (C * A))⁻¹) * cheb j ((a * (C * A) : SU2) : ℍ).re := by
    intro a
    congr 2
    · group
    · rw [re_comm, ← mul_assoc, re_comm]
  have e2 : ((b * (C * A) : SU2) : ℍ).re = ((A * b * C : SU2) : ℍ).re := by
    rw [← mul_assoc, re_comm, ← mul_assoc]
  rw [integral_congr_ae (Eventually.of_forall e1),
    integral_mul_right_eq_self (fun x : SU2 => wt β ((b * (C * A)) * x⁻¹) * cheb j (x : ℍ).re)
      (C * A), weight_char hβ, e2]

theorem chain_cont (β : ℝ) (j : ℕ) {n : ℕ} (x : Fin n → SU2) (A B : SU2) :
    Continuous fun y : Fin n → SU2 =>
      (∏ e, wt β (x e * (y e)⁻¹)) * cheb j ((A * hol y * B : SU2) : ℍ).re :=
  (continuous_finsetProd _ fun e _ => (wt_cont β).comp
      (continuous_const.mul (continuous_apply e).inv)).mul
    ((cheb_cont j).comp (Quaternion.continuous_re.comp (continuous_subtype_val.comp
      ((continuous_const.mul (hol_cont n)).mul continuous_const))))

/-- **The links can be integrated one at a time.** -/
theorem chain {β : ℝ} (hβ : 0 < β) (j : ℕ) : ∀ (n : ℕ) (x : Fin n → SU2) (A B : SU2),
    ∫ y, (∏ e, wt β (x e * (y e)⁻¹)) * cheb j ((A * hol y * B : SU2) : ℍ).re ∂links n =
      lam β j ^ n * cheb j ((A * hol x * B : SU2) : ℍ).re
  | 0, x, A, B => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hol_zero, mul_one, pow_zero,
      integral_const, probReal_univ, one_smul]
  | n + 1, x, A, B => by
    rw [links_succ n _ (chain_cont β j x A B)]
    have e : ∀ a : SU2, ∫ y, (∏ e, wt β (x e * ((Fin.cons a y : Fin (n + 1) → SU2) e)⁻¹)) *
        cheb j ((A * hol (Fin.cons a y : Fin (n + 1) → SU2) * B : SU2) : ℍ).re ∂links n =
        lam β j ^ n * (wt β (x 0 * a⁻¹) *
          cheb j ((A * a * (hol (fun i => x i.succ) * B) : SU2) : ℍ).re) := by
      intro a
      have e3 : ∀ y : Fin n → SU2,
          (∏ e, wt β (x e * ((Fin.cons a y : Fin (n + 1) → SU2) e)⁻¹)) *
            cheb j ((A * hol (Fin.cons a y : Fin (n + 1) → SU2) * B : SU2) : ℍ).re =
          wt β (x 0 * a⁻¹) * ((∏ e, wt β (x e.succ * (y e)⁻¹)) *
            cheb j ((A * a * hol y * B : SU2) : ℍ).re) := by
        intro y
        rw [Fin.prod_univ_succ, hol_cons]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
      rw [integral_congr_ae (Eventually.of_forall e3), integral_const_mul,
        chain hβ j n (fun i => x i.succ) (A * a) B, mul_assoc (A * a)]
      ring
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
      one_link hβ j (x 0) A (hol (fun i => x i.succ) * B), hol_succ x, pow_succ]
    simp only [mul_assoc]

/-! ## The characters of the holonomy -/

/-- The character `U_j (Re hol)` of the holonomy, the wave function of spin `j/2`. -/
def mode (j : ℕ) : C(Fin L → SU2, ℂ) :=
  ⟨fun y => (cheb j ((hol y : SU2) : ℍ).re : ℂ),
    Complex.continuous_ofReal.comp ((cheb_cont j).comp
      (Quaternion.continuous_re.comp (continuous_subtype_val.comp (hol_cont L))))⟩

theorem mode_apply (j : ℕ) (y : Fin L → SU2) :
    mode L j y = (cheb j ((hol y : SU2) : ℍ).re : ℂ) := rfl

theorem mode_gauge (j : ℕ) (v y : Fin L → SU2) :
    mode L j (WilsonTransfer.gauge id (tgt L) v y) = mode L j y := by
  rw [mode_apply, mode_apply, hol_re_gauge]

/-- With at least one link the holonomy is distributed by the invariant measure. -/
theorem hol_integral (n : ℕ) (f : SU2 → ℝ) (hf : Continuous f) :
    ∫ y, f (hol y) ∂links (n + 1) = ∫ z, f z ∂haarS := by
  rw [links_succ n (fun y => f (hol y)) (hf.comp (hol_cont _))]
  simp_rw [hol_cons]
  have hi : Integrable (Function.uncurry fun (a : SU2) (y : Fin n → SU2) => f (a * hol y))
      (haarS.prod (links n)) :=
    (hf.comp (continuous_fst.mul ((hol_cont n).comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_right_eq_self (μ := haarS) f]
  simp only [integral_const, probReal_univ, one_smul]

/-- A gauge transformation preserves the invariant measure on the links. -/
theorem gauge_integral (v : Fin L → SU2) (G : (Fin L → SU2) → ℂ) :
    ∫ y, G (WilsonTransfer.gauge id (tgt L) v y) ∂links L = ∫ y, G y ∂links L := by
  have e : ∀ y, WilsonTransfer.gauge id (tgt L) v y = v * y * fun e => (v (tgt L e))⁻¹ := by
    intro y
    funext e
    rfl
  simp_rw [e]
  rw [integral_mul_left_eq_self (fun z => G (z * fun e => (v (tgt L e))⁻¹)) v,
    integral_mul_right_eq_self G]

/-- Without temporal links each character is an eigenfunction of the kernel. -/
theorem free_mode {β : ℝ} (hβ : 0 < β) (j : ℕ) (x : Fin L → SU2) :
    ∫ y, (su2Colour.kernel β x y : ℂ) * mode L j y ∂links L =
      ((lam β j ^ L : ℝ) : ℂ) * mode L j x := by
  have h := chain hβ j L x 1 1
  simp only [one_mul, mul_one] at h
  have e : ∀ y, (su2Colour.kernel β x y : ℂ) * mode L j y =
      (((∏ e, wt β (x e * (y e)⁻¹)) * cheb j ((hol y : SU2) : ℍ).re : ℝ) : ℂ) := by
    intro y
    rw [kernel_prod, mode_apply, Complex.ofReal_mul]
  calc ∫ y, (su2Colour.kernel β x y : ℂ) * mode L j y ∂links L
      = ∫ y, (((∏ e, wt β (x e * (y e)⁻¹)) * cheb j ((hol y : SU2) : ℍ).re : ℝ) : ℂ)
          ∂links L := integral_congr_ae (Eventually.of_forall e)
    _ = ((∫ y, (∏ e, wt β (x e * (y e)⁻¹)) * cheb j ((hol y : SU2) : ℍ).re ∂links L : ℝ) :
          ℂ) := integral_complex_ofReal
    _ = ((lam β j ^ L : ℝ) : ℂ) * mode L j x := by rw [h, mode_apply, Complex.ofReal_mul]

/-- The integrand of the transfer operator on a character, at fixed temporal links. -/
def gint (β : ℝ) (j : ℕ) (x y v : Fin L → SU2) : ℂ :=
  (su2Colour.kernel β x (WilsonTransfer.gauge id (tgt L) v y) : ℂ) * mode L j y

section Transfer
variable (ν : Measure (Fin L → SU2)) [IsProbabilityMeasure ν]

/-- **The temporal links drop out.** For any law of the temporal gauge transformations, Wilson's
transfer kernel multiplies the character `U_j (Re hol)` by the `L`-th power of
`c β (j+1)/(π β)`. -/
theorem transfer_mode {β : ℝ} (hβ : 0 < β) (j : ℕ) (x : Fin L → SU2) :
    ∫ y, (su2Colour.transfer id (tgt L) ν β x y : ℂ) * mode L j y ∂links L =
      ((lam β j ^ L : ℝ) : ℂ) * mode L j x := by
  have hc : Continuous (Function.uncurry (gint L β j x)) := by
    have h1 := su2Colour.link_cont id (tgt L) β
      (X := (Fin L → SU2) × (Fin L → SU2)) (fun _ => x) Prod.fst Prod.snd
      continuous_const continuous_fst continuous_snd
    exact (Complex.continuous_ofReal.comp h1).mul ((mode L j).continuous.comp continuous_fst)
  have hi : Integrable (Function.uncurry (gint L β j x)) ((links L).prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ y, (su2Colour.transfer id (tgt L) ν β x y : ℂ) * mode L j y =
      ∫ v, gint L β j x y v ∂ν := by
    intro y
    show _ = ∫ v, (su2Colour.kernel β x (WilsonTransfer.gauge id (tgt L) v y) : ℂ) *
      mode L j y ∂ν
    rw [WilsonTransfer.Colour.transfer, ← integral_complex_ofReal, ← integral_mul_const]
  have h2 : ∀ v, ∫ y, gint L β j x y v ∂links L = ((lam β j ^ L : ℝ) : ℂ) * mode L j x := by
    intro v
    calc ∫ y, gint L β j x y v ∂links L
        = ∫ y, (su2Colour.kernel β x (WilsonTransfer.gauge id (tgt L) v y) : ℂ) *
            mode L j (WilsonTransfer.gauge id (tgt L) v y) ∂links L := by
          congr 1
          funext y
          rw [gint, mode_gauge]
      _ = ∫ y, (su2Colour.kernel β x y : ℂ) * mode L j y ∂links L :=
          gauge_integral L v (fun y => (su2Colour.kernel β x y : ℂ) * mode L j y)
      _ = _ := free_mode L hβ j x
  simp_rw [h1]
  rw [integral_integral_swap hi]
  simp_rw [h2]
  simp only [integral_const, probReal_univ, one_smul]

end Transfer

/-! ## Wilson-loop probes -/

/-- The probe `(1 + cos x · Re hol)/2`: a Wilson loop in the defining representation, half its
trace, with strength `cos x`. -/
def wloopMap : C(ℝ × (Fin L → SU2), ℝ) :=
  ⟨fun p => (1 + Real.cos p.1 * ((hol p.2 : SU2) : ℍ).re) / 2,
    (continuous_const.add ((Real.continuous_cos.comp continuous_fst).mul
      (Quaternion.continuous_re.comp (continuous_subtype_val.comp
        ((hol_cont L).comp continuous_snd))))).div_const 2⟩

def wloop (x : ℝ) : C(Fin L → SU2, ℝ) := (wloopMap L).curry x

theorem wloop_apply (x : ℝ) (y : Fin L → SU2) :
    wloop L x y = (1 + Real.cos x * ((hol y : SU2) : ℍ).re) / 2 := rfl

theorem cplx_wloop (x : ℝ) (y : Fin L → SU2) :
    cplx (wloop L x) y = (((1 + Real.cos x * ((hol y : SU2) : ℍ).re) / 2 : ℝ) : ℂ) := rfl

theorem wloop_cont : Continuous (wloop L) := (wloopMap L).curry.continuous

theorem wloop_unit (x : ℝ) (y : Fin L → SU2) : 0 ≤ wloop L x y ∧ wloop L x y ≤ 1 := by
  have h1 := abs_re_le (hol y)
  have h2 := Real.abs_cos_le_one x
  have h3 : |Real.cos x * ((hol y : SU2) : ℍ).re| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h2 (abs_nonneg _) h1
  rw [wloop_apply]
  constructor <;> linarith [(abs_le.mp h3).1, (abs_le.mp h3).2]

/-- A Wilson loop on the trivial character gives spin one half. -/
theorem wloop_mode_zero (x : ℝ) :
    cplx (wloop L x) * mode L 0 = (1/2 : ℂ) • mode L 0 + (strength x / 4) • mode L 1 := by
  ext y
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mode_apply, cheb_zero, cheb_one, cplx_wloop, strength]
  push_cast
  ring

/-- **A Wilson loop moves the spin up or down by one half**: the Chebyshev recursion. -/
theorem wloop_mode_succ (x : ℝ) (k : ℕ) :
    cplx (wloop L x) * mode L (k + 1) = (1/2 : ℂ) • mode L (k + 1) +
      (strength x / 4) • mode L (k + 2) + (conj (strength x) / 4) • mode L k := by
  ext y
  have h := congrArg (fun r : ℝ => (r : ℂ)) (cheb_succ k ((hol y : SU2) : ℍ).re)
  push_cast at h
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mode_apply, cplx_wloop, strength, Complex.conj_ofReal]
  push_cast
  linear_combination (Complex.cos (x : ℂ) / 4) * h

/-! ## The flux space and its probes -/

/-- Two bounded operators on the SU(2) flux space that agree on every basis vector are equal. -/
theorem ext_singleN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L₁ L₂ : L2 ℕ →L[ℂ] E) (h : ∀ j : ℕ, L₁ (lp.single 2 j 1) = L₂ (lp.single 2 j 1)) :
    L₁ = L₂ := by
  ext f
  have hs : HasSum (fun j => (lp.single 2 j (f j) : L2 ℕ)) f :=
    lp.hasSum_single (by simp) f
  have e : ∀ j, L₁ (lp.single 2 j (f j)) = L₂ (lp.single 2 j (f j)) := by
    intro j
    have : (lp.single 2 j (f j) : L2 ℕ) = f j • (lp.single 2 j (1 : ℂ) : L2 ℕ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]
  have h1 := L₁.hasSum hs
  have h2 := L₂.hasSum hs
  simp only [e] at h1
  exact h1.unique h2

theorem probe_ketN_succ (c : ℂ) (k : ℕ) :
    probe Nat.succ Nat.succ_injective c (ketN (k + 1)) =
      (1/2 : ℂ) • ketN (k + 1) + (c / 4) • ketN (k + 2) + (conj c / 4) • ketN k := by
  have h1 : back Nat.succ Nat.succ_injective (ketN (k + 1)) = ketN k :=
    back_single_of Nat.succ Nat.succ_injective k 1
  have h2 : shift Nat.succ Nat.succ_injective (ketN (k + 1)) = ketN (k + 2) :=
    shift_single Nat.succ Nat.succ_injective (k + 1) 1
  rw [probe_apply, loop_apply, h1, h2]
  module

/-! ## The ground state -/

section Wilson
variable (ν : Measure (Fin L → SU2)) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β)

/-- One transfer step of Wilson's SU(2) theory on the circle of `L` links: the slice of row 7e. -/
abbrev slice : WilsonTransfer.Step (Fin L → SU2) :=
  su2Colour.slice id (tgt L) ν (links L) hβ.le

theorem slice_μ : (slice L ν hβ).μ = links L := rfl

theorem kfun_mode (j : ℕ) :
    kfun (slice L ν hβ) (ℓ[slice L ν hβ] (mode L j)) = ((lam β j ^ L : ℝ) : ℂ) • mode L j := by
  ext x
  rw [kfun_vec, ContinuousMap.smul_apply, smul_eq_mul]
  exact transfer_mode L ν hβ j x

theorem act_one (x : Fin L → SU2) :
    (slice L ν hβ).act 1 x = lam β 0 ^ L * (1 : C(Fin L → SU2, ℝ)) x := by
  have e : cplx (1 : C(Fin L → SU2, ℝ)) = mode L 0 := by
    ext y
    simp [cplx, mode_apply, cheb_zero]
  have h := DFunLike.congr_fun (kfun_real (slice L ν hβ) 1) x
  rw [e, kfun_mode, ContinuousMap.smul_apply, smul_eq_mul, mode_apply, cheb_zero,
    Complex.ofReal_one, mul_one] at h
  have h3 : lam β 0 ^ L = (slice L ν hβ).act 1 x := Complex.ofReal_injective h
  rw [ContinuousMap.one_apply, mul_one]
  exact h3.symm

/-- The constant function is a positive ground state. -/
def rground : Ground (slice L ν hβ) where
  r := lam β 0 ^ L
  f := 1
  pos := pow_pos (lam_pos hβ) L
  fpos _ := by simp
  eigen x := act_one L ν hβ x

/-- The Perron ground state that row 7e chooses for Wilson's theory. -/
def gW : Ground (slice L ν hβ) :=
  Classical.choice (Kernel.wilson_ground id (tgt L) su2Colour ν (links L) hβ.le)

/-- Every positive ground state is constant. -/
theorem ground_const (g : Ground (slice L ν hβ)) :
    g.r = lam β 0 ^ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ x, g.f x = c := by
  obtain ⟨e, c, hc, hf⟩ := Links.ground_eq (slice L ν hβ) g (rground L ν hβ) (fun _ => 1)
  exact ⟨e, c, hc, fun x => by simpa [rground] using hf x⟩

theorem mode_orthonormal (hL : 0 < L) :
    Orthonormal ℂ (fun j : ℕ => ℓ[slice L ν hβ] (mode L j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [orthonormal_iff_ite]
  intro j k
  show ⟪ℓ[slice (n + 1) ν hβ] (mode (n + 1) j), ℓ[slice (n + 1) ν hβ] (mode (n + 1) k)⟫_ℂ =
    if j = k then 1 else 0
  rw [inner_vec, slice_μ]
  have e : ∀ y : Fin (n + 1) → SU2, conj (mode (n + 1) j y) * mode (n + 1) k y =
      ((cheb j ((hol y : SU2) : ℍ).re * cheb k ((hol y : SU2) : ℍ).re : ℝ) : ℂ) := by
    intro y
    rw [mode_apply, mode_apply, Complex.conj_ofReal, Complex.ofReal_mul]
  have hc : Continuous fun z : SU2 => cheb j (z : ℍ).re * cheb k (z : ℍ).re :=
    ((cheb_cont j).comp (Quaternion.continuous_re.comp continuous_subtype_val)).mul
      ((cheb_cont k).comp (Quaternion.continuous_re.comp continuous_subtype_val))
  simp_rw [e]
  rw [integral_complex_ofReal,
    hol_integral n (fun z : SU2 => cheb j (z : ℍ).re * cheb k (z : ℍ).re) hc, char_orth]
  split_ifs <;> simp

/-- The characters: an isometry from the SU(2) flux space into the square-integrable functions of
the links, sending spin `j/2` to the character `U_j (Re hol)`. -/
def chiU (hL : 0 < L) : L2 ℕ →ₗᵢ[ℂ] Lp ℂ 2 (slice L ν hβ).μ :=
  (mode_orthonormal L ν hβ hL).orthogonalFamily.linearIsometry

theorem chiU_single (hL : 0 < L) (j : ℕ) (z : ℂ) :
    chiU L ν hβ hL (lp.single 2 j z) = z • ℓ[slice L ν hβ] (mode L j) := by
  rw [chiU, OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply]

theorem chiU_ketN (hL : 0 < L) (j : ℕ) : chiU L ν hβ hL (ketN j) = ℓ[slice L ν hβ] (mode L j) :=
  (chiU_single L ν hβ hL j 1).trans (one_smul ℂ _)

variable [ν.IsMulLeftInvariant]

/-- **Wilson's SU(2) lattice gauge theory** on a spatial circle of `L` links: the regulated theory
of row 7e, with the invariant measure on the spatial links and Wilson-loop probes in the defining
representation. -/
def lattice : Data ℝ :=
  Kernel.wilson id (tgt L) su2Colour ν (links L) hβ.le (wloop L) (wloop_unit L) (wloop_cont L)

/-- Its sample, with the ground state chosen in row 7e. -/
def csample : Sample ℝ (Lp ℂ 2 (slice L ν hβ).μ) :=
  Kernel.sample (slice L ν hβ) (gW L ν hβ) (su2Colour.transfer_symmetric id (tgt L) ν β)
    (su2Colour.form_nonneg id (tgt L) ν (links L) hβ.le) (wloop L) (wloop_unit L)

theorem lattice_table : (lattice L ν hβ).table = (csample L ν hβ).table := rfl

/-- **The SU(2) flux form of the transfer matrix, derived on `L` links.** The normalized transfer
step multiplies the character of spin `j/2` by `(I_{j+1}(β)/I_1(β)) ^ L`. -/
theorem T_mode (j : ℕ) :
    (csample L ν hβ).T (ℓ[slice L ν hβ] (mode L j)) =
      ((Bessel.s β j ^ L : ℝ) : ℂ) • ℓ[slice L ν hβ] (mode L j) := by
  obtain ⟨e, -⟩ := ground_const L ν hβ (gW L ν hβ)
  change (((gW L ν hβ).r : ℂ)⁻¹) • op (slice L ν hβ) (ℓ[slice L ν hβ] (mode L j)) = _
  rw [e, op_apply, kfun_mode, map_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← inv_pow, ← mul_pow, inv_mul_eq_div,
    lam_ratio hβ]

theorem A_mode_zero (x : ℝ) :
    (csample L ν hβ).A x (ℓ[slice L ν hβ] (mode L 0)) =
      (1/2 : ℂ) • ℓ[slice L ν hβ] (mode L 0) + (strength x / 4) • ℓ[slice L ν hβ] (mode L 1) := by
  change mult (slice L ν hβ) (wloop L x) (ℓ[slice L ν hβ] (mode L 0)) = _
  rw [mult_vec, wloop_mode_zero, map_add, map_smul, map_smul]

theorem A_mode_succ (x : ℝ) (k : ℕ) :
    (csample L ν hβ).A x (ℓ[slice L ν hβ] (mode L (k + 1))) =
      (1/2 : ℂ) • ℓ[slice L ν hβ] (mode L (k + 1)) +
        (strength x / 4) • ℓ[slice L ν hβ] (mode L (k + 2)) +
          (conj (strength x) / 4) • ℓ[slice L ν hβ] (mode L k) := by
  change mult (slice L ν hβ) (wloop L x) (ℓ[slice L ν hβ] (mode L (k + 1))) = _
  rw [mult_vec, wloop_mode_succ, map_add, map_add, map_smul, map_smul, map_smul]

/-- The vacua correspond: spin zero is the constant function, Wilson's vacuum. -/
theorem U_vac (hL : 0 < L) : chiU L ν hβ hL (su2 β hβ L).Ω = (csample L ν hβ).Ω := by
  obtain ⟨-, c, hc, hf⟩ := ground_const L ν hβ (gW L ν hβ)
  have e : cplx (gW L ν hβ).f = (c : ℂ) • mode L 0 := by
    ext y
    rw [ContinuousMap.smul_apply, mode_apply, cheb_zero, Complex.ofReal_one, smul_eq_mul,
      mul_one]
    show ((gW L ν hβ).f y : ℂ) = c
    rw [hf y]
  have hn : ‖ℓ[slice L ν hβ] (mode L 0)‖ = 1 := (mode_orthonormal L ν hβ hL).1 0
  change chiU L ν hβ hL (lp.single 2 0 1) =
    ((‖ℓ[slice L ν hβ] (cplx (gW L ν hβ).f)‖ : ℂ)⁻¹) • ℓ[slice L ν hβ] (cplx (gW L ν hβ).f)
  rw [e, map_smul, norm_smul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le,
    chiU_single, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_smul]

/-- The transfer operators correspond. -/
theorem U_T (hL : 0 < L) (v : L2 ℕ) :
    chiU L ν hβ hL ((su2 β hβ L).T v) = (csample L ν hβ).T (chiU L ν hβ hL v) := by
  have h := ext_singleN ((chiU L ν hβ hL).toContinuousLinearMap.comp (su2 β hβ L).T)
    ((csample L ν hβ).T.comp (chiU L ν hβ hL).toContinuousLinearMap) (fun j => by
      have hT : (su2 β hβ L).T (lp.single 2 j 1) =
          ((Bessel.s β j ^ L : ℝ) : ℂ) • lp.single 2 j 1 :=
        diag_single (fun j : ℕ => Bessel.s β j ^ L) (fun _ => abs_le_one
          (pow_nonneg (Bessel.s_nonneg hβ _) L) (pow_le_one₀ (Bessel.s_nonneg hβ _)
            (Bessel.s_le hβ _))) j 1
      show chiU L ν hβ hL ((su2 β hβ L).T (lp.single 2 j 1)) =
        (csample L ν hβ).T (chiU L ν hβ hL (lp.single 2 j 1))
      rw [hT, map_smul, chiU_single, one_smul, T_mode])
  exact DFunLike.congr_fun h v

/-- Each flux probe corresponds to its Wilson-loop partner. -/
theorem U_A (hL : 0 < L) (x : ℝ) (v : L2 ℕ) :
    chiU L ν hβ hL ((su2 β hβ L).A x v) = (csample L ν hβ).A x (chiU L ν hβ hL v) := by
  have h := ext_singleN ((chiU L ν hβ hL).toContinuousLinearMap.comp ((su2 β hβ L).A x))
    (((csample L ν hβ).A x).comp (chiU L ν hβ hL).toContinuousLinearMap) (fun j => by
      show chiU L ν hβ hL ((su2 β hβ L).A x (lp.single 2 j 1)) =
        (csample L ν hβ).A x (chiU L ν hβ hL (lp.single 2 j 1))
      rcases j with _ | k
      · have hA : (su2 β hβ L).A x (lp.single 2 0 1) =
            (1/2 : ℂ) • ketN 0 + (strength x / 4) • ketN 1 :=
          probe_ketN (strength x)
        rw [hA, chiU_single, one_smul, A_mode_zero, map_add, map_smul, map_smul, chiU_ketN,
          chiU_ketN]
      · have hA : (su2 β hβ L).A x (lp.single 2 (k + 1) 1) = (1/2 : ℂ) • ketN (k + 1) +
            (strength x / 4) • ketN (k + 2) + (conj (strength x) / 4) • ketN k :=
          probe_ketN_succ (strength x) k
        rw [hA, chiU_single, one_smul, A_mode_succ, map_add, map_add, map_smul, map_smul,
          map_smul, chiU_ketN, chiU_ketN, chiU_ketN])
  exact DFunLike.congr_fun h v

theorem letters_map (hL : 0 < L) (a : Symbol ℝ) (v : L2 ℕ) :
    chiU L ν hβ hL ((su2 β hβ L).letters a v) =
      (csample L ν hβ).letters a (chiU L ν hβ hL v) := by
  cases a with
  | none => exact U_T L ν hβ hL v
  | some x =>
    show chiU L ν hβ hL ((su2 β hβ L).T ((su2 β hβ L).A x ((su2 β hβ L).T v))) =
      (csample L ν hβ).T ((csample L ν hβ).A x ((csample L ν hβ).T (chiU L ν hβ hL v)))
    rw [U_T, U_A, U_T]

/-- **Wilson's SU(2) theory on `L` links has the tables of the SU(2) flux model** of row 7f, with
transfer factors `s β j ^ L`, for every law of the temporal gauge transformations. -/
theorem tables_agree (hL : 0 < L) (w : List (Symbol ℝ)) :
    (lattice L ν hβ).table w = (su2 β hβ L).table w :=
  (Links.iso_responses (chiU L ν hβ hL) (U_vac L ν hβ hL) (letters_map L ν hβ hL) w).symm

end Wilson

/-! ## Several transfer steps per letter -/

variable {β : ℝ} (hβ : 0 < β)

theorem iterate_apply (n : ℕ) (v : L2 ℕ) (k : ℕ) :
    ((⇑(su2 β hβ L).T)^[n] v) k = ((Bessel.s β k ^ (L * n) : ℝ) : ℂ) * v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((Bessel.s β k ^ L : ℝ) : ℂ) * ((⇑(su2 β hβ L).T)^[n] v) k = _
    rw [ih, Nat.mul_succ, pow_add]
    push_cast
    ring

theorem su2_iterate (n : ℕ) (v : L2 ℕ) : (su2 β hβ (L * n)).T v = (⇑(su2 β hβ L).T)^[n] v := by
  refine lp.ext (funext fun k => ?_)
  rw [iterate_apply]
  rfl

theorem su2_spread {n : ℕ} (hn : 1 ≤ n) (w : List (Symbol ℝ)) :
    (su2 β hβ L).table (Abelian.spread n w) = (su2 β hβ (L * n)).table w :=
  Abelian.table_spread (su2 β hβ L) (su2 β hβ (L * n)) hn (su2_iterate L hβ n) rfl
    (fun _ _ => rfl) w

/-- With `n` transfer steps per letter, Wilson's SU(2) tables on `L` links are those of the flux
model with transfer factors `s β j ^ (L n)`. -/
theorem lattice_spread (ν : Measure (Fin L → SU2)) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) (w : List (Symbol ℝ)) :
    (lattice L ν hβ).table (Abelian.spread n w) = (su2 β hβ (L * n)).table w := by
  rw [tables_agree L ν hβ hL, su2_spread L hβ hn]

/-- **Continuum limit of Wilson's SU(2) theory on a circle of links.** If `β → ∞` while the
numbers of links `L` and of transfer steps per letter `n` satisfy `L n/β → τ`, Wilson's tables
converge to the continuum theory, in which spin `j/2` has energy `τ j(j+2)/2`. -/
theorem lattice_tendsto {ι : Type*} {l : Filter ι} {β : ι → ℝ} {L n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 < β k) (hL : ∀ k, 0 < L k) (hn1 : ∀ k, 1 ≤ n k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β l atTop) (hLn : Tendsto (fun k => (L k : ℝ) * n k / β k) l (𝓝 τ))
    (w : List (Symbol ℝ)) :
    Tendsto (fun k => (lattice (L k) (links (L k)) (hβ0 k)).table (Abelian.spread (n k) w)) l
      (𝓝 ((su2Limit τ hτ).table w)) := by
  have e : (fun k => (lattice (L k) (links (L k)) (hβ0 k)).table (Abelian.spread (n k) w)) =
      fun k => (su2 (β k) (hβ0 k) (L k * n k)).table w :=
    funext fun k => lattice_spread (L k) (hβ0 k) (links (L k)) (hL k) (hn1 k) w
  rw [e]
  refine su2_tendsto hβ0 hτ hβ ?_ w
  simpa only [Nat.cast_mul] using hLn

/-- **The SU(2) area law on a circle of links.** Two Wilson-loop probes `2n` transfer steps apart
have the continuum correlation `1/4 + e^{-3τ} cos x cos y/16`. -/
theorem lattice_area {ι : Type*} {l : Filter ι} {β : ι → ℝ} {L n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 < β k) (hL : ∀ k, 0 < L k) (hn1 : ∀ k, 1 ≤ n k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β l atTop) (hLn : Tendsto (fun k => (L k : ℝ) * n k / β k) l (𝓝 τ))
    (x y : ℝ) :
    Tendsto (fun k => (lattice (L k) (links (L k)) (hβ0 k)).table
      (Abelian.spread (n k) [some y, some x])) l
      (𝓝 ((1/4 + Real.exp (-(3 * τ)) * Real.cos x * Real.cos y / 16 : ℝ) : ℂ)) := by
  rw [← su2Limit_pair τ hτ x y]
  exact lattice_tendsto hβ0 hL hn1 hτ hβ hLn _

end
end Theory.EuclideanWord.SU2Links
